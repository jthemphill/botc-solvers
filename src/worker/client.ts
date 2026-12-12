import type { PuzzleDoc } from "../schema/puzzleDoc";
import type { Solved, SolveRequest, SolveResponse } from "./protocol";

export type SolverWorker = {
  onmessage: ((event: MessageEvent<SolveResponse>) => void) | null;
  onerror: ((event: ErrorEvent) => void) | null;
  postMessage(request: SolveRequest): void;
  terminate(): void;
};

/** Reuse an idle worker. Stop the worker to cancel a synchronous WASM call. */
export class SolverClient {
  private worker?: SolverWorker;
  private pending?: { id: number; reject: (error: unknown) => void };
  private counter = 0;
  constructor(private readonly createWorker: () => SolverWorker) {}

  cancel(): void {
    if (this.pending) this.dispose();
  }

  dispose(error: unknown = new DOMException("The solve was superseded.", "AbortError")): void {
    this.worker?.terminate();
    this.worker = undefined;
    this.pending?.reject(error);
    this.pending = undefined;
  }

  async solve(doc: PuzzleDoc, limit?: number): Promise<Solved> {
    this.cancel();
    const worker = (this.worker ??= this.createWorker());
    const id = ++this.counter;
    return new Promise((resolve, reject) => {
      this.pending = { id, reject };
      worker.onmessage = ({ data }) => {
        if (this.pending?.id !== data.id || worker !== this.worker) return;
        this.pending = undefined;
        if (data.type === "solved") resolve(data);
        else reject(new Error(data.message));
      };
      worker.onerror = ({ message }) => {
        if (worker === this.worker) this.dispose(new Error(message || "Solver worker failed."));
      };
      try {
        worker.postMessage({ type: "solve", id, doc, limit });
      } catch (error) {
        this.dispose(error);
      }
    });
  }
}
