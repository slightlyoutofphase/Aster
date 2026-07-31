/**
 * @file main.tsx
 * @module aster.studio.ui.main
 *
 * The Vite entry point for the Aster Transpiler Studio React UI.
 *
 * Mounts the {@link App} component into the `#root` div in `index.html`.
 * The Studio UI is airgapped from the compiler (§21.1): it never
 * imports anything from `src/compiler/` — it communicates with the
 * compiler exclusively via the Express backend in `src/server/StudioServer.ts`,
 * which spawns the `asterc` CLI as an external process (§21.3).
 */

import { StrictMode } from "react";
import { createRoot } from "react-dom/client";
import { App } from "./App";
import "./index.css";

const rootEl: HTMLElement | null = document.getElementById("root");
if (rootEl === null) {
  // The Vite `index.html` template guarantees `#root` is present.
  // If it is missing, the build is broken; surface the error to the
  // browser console and abort the mount.
  console.error("Studio UI: #root element not found in index.html");
} else {
  createRoot(rootEl).render(
    <StrictMode>
      <App />
    </StrictMode>,
  );
}
