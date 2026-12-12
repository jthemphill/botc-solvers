import { expect, test } from "bun:test";
import { SolverClient, type SolverWorker } from "./client";
import type { PuzzleDoc } from "../schema/puzzleDoc";
import type { Solved, SolveRequest, SolveResponse } from "./protocol";
const doc: PuzzleDoc = { players: ["A"], script: ["Chef"], claims: [] };
const result: Solved = {
  worlds: [],
  summary: {
    status: "unsat",
    complete: true,
    stopped: "exhausted",
    projection: "initialCharacters",
    buildMs: 0,
    metrics: { variables: 0, clauses: 1, backendCalls: 1, finalizeMs: 0, solveMs: 0 },
  },
};
class FakeWorker implements SolverWorker {
  onmessage: SolverWorker["onmessage"] = null;
  onerror: SolverWorker["onerror"] = null;
  stopped = false;
  request?: SolveRequest;
  postMessage(request: SolveRequest) {
    this.request = request;
  }
  terminate() {
    this.stopped = true;
  }
  complete() {
    this.onmessage?.({ data: { type: "solved", id: this.request!.id, ...result } } as MessageEvent<SolveResponse>);
  }
}
test("superseding a synchronous WASM job terminates it and ignores its stale reply", async () => {
  const workers: FakeWorker[] = [];
  const client = new SolverClient(() => {
    const worker = new FakeWorker();
    workers.push(worker);
    return worker;
  });
  const first = client.solve(doc).catch((error: Error) => error.name);
  const second = client.solve(doc);
  expect(await first).toBe("AbortError");
  expect(workers[0]!.stopped).toBe(true);
  workers[0]!.complete();
  expect(workers[1]!.stopped).toBe(false);
  workers[1]!.complete();
  expect(await second).toMatchObject(result);
  expect(workers[1]!.stopped).toBe(false);
  client.dispose();
  expect(workers[1]!.stopped).toBe(true);
});
test("a reused worker ignores replies from the previous request", async () => {
  const worker = new FakeWorker();
  const client = new SolverClient(() => worker);
  const first = client.solve(doc);
  const id = worker.request!.id;
  worker.complete();
  await first;
  const next = client.solve(doc);
  worker.onmessage?.({ data: { type: "error", id, message: "stale" } } as MessageEvent<SolveResponse>);
  worker.complete();
  expect(await next).toMatchObject(result);
  client.dispose();
});

test("worker failure rejects the request and the next solve can recover", async () => {
  const workers: FakeWorker[] = [];
  const client = new SolverClient(() => {
    const worker = new FakeWorker();
    workers.push(worker);
    return worker;
  });
  const failure = client.solve(doc).catch((error: Error) => error.message);
  workers[0]!.onerror?.({ message: "runtime failure" } as ErrorEvent);
  expect(await failure).toBe("runtime failure");
  expect(workers[0]!.stopped).toBe(true);
  const next = client.solve(doc);
  workers[1]!.complete();
  await next;
  client.dispose();
});

test("a failed post stops its worker and the client can retry", async () => {
  const broken = new FakeWorker();
  broken.postMessage = () => {
    throw new Error("clone failed");
  };
  const replacement = new FakeWorker();
  const client = new SolverClient(() => (broken.stopped ? replacement : broken));
  expect(await client.solve(doc).catch((error: Error) => error.message)).toBe("clone failed");
  expect(broken.stopped).toBe(true);
  const retry = client.solve(doc);
  replacement.complete();
  expect(await retry).toMatchObject(result);
  client.dispose();
});
