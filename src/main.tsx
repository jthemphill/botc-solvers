import { StrictMode } from "react";
import { createRoot } from "react-dom/client";
import "./styles.css";
import { App } from "./App";
import { restoreWorkspace } from "./workspace";

const container = document.getElementById("root");
if (!container) throw new Error("Missing #root");
const root = createRoot(container);
void restoreWorkspace().then((initial) =>
  root.render(
    <StrictMode>
      <App initial={initial} />
    </StrictMode>,
  ),
);
