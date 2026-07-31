/**
 * @file dev-studio.ts
 * @module aster.studio.scripts.dev_studio
 *
 * Convenience launcher that starts both the Express Studio server
 * (`src/server/StudioServer.ts` on port 3000) and the Vite dev server
 * (`vite` on port 5173 with a `/api` proxy to the Express server).
 *
 * Usage: `npm run dev`
 *
 * The script spawns both processes as children of the current shell
 * and wires their `stdout` / `stderr` to the parent terminal. When the
 * parent process receives `SIGINT` (Ctrl-C), both children are
 * terminated cleanly.
 */

import { spawn, type ChildProcess } from "node:child_process";
import { resolve } from "node:path";

/**
 * The absolute path to the project root (the directory containing
 * `package.json`).
 */
const PROJECT_ROOT: string = resolve(import.meta.dirname ?? ".", "..");

/**
 * The list of child processes spawned by this script. Tracked so they
 * can be terminated cleanly on `SIGINT`.
 */
const children: ChildProcess[] = [];

/**
 * Terminate all tracked child processes and exit the parent process.
 *
 * @param code - The exit code.
 */
function shutdown(code: number): void {
  for (const child of children) {
    if (!child.killed) {
      child.kill("SIGTERM");
    }
  }
  process.exit(code);
}

process.on("SIGINT", () => {
  shutdown(130);
});

process.on("SIGTERM", () => {
  shutdown(143);
});

/**
 * Spawn a child process and wire its stdio to the parent terminal.
 *
 * @param label     - The prefix label for log lines (e.g. `"server"`).
 * @param command   - The command to spawn (e.g. `"npx"`).
 * @param args      - The command arguments.
 * @param envExtras - Optional extra environment variables.
 * @returns The spawned {@link ChildProcess}.
 */
function spawnChild(
  label: string,
  command: string,
  args: readonly string[],
  envExtras: Record<string, string> = {},
): ChildProcess {
  const child: ChildProcess = spawn(command, args, {
    cwd: PROJECT_ROOT,
    env: { ...process.env, ...envExtras },
    stdio: ["ignore", "inherit", "inherit"],
  });
  child.on("error", (err: Error) => {
    process.stderr.write(`[dev-studio] ${label} error: ${err.message}\n`);
  });
  child.on("exit", (code: number | null, signal: NodeJS.Signals | null) => {
    if (code !== null) {
      process.stderr.write(`[dev-studio] ${label} exited with code ${code}\n`);
      shutdown(code);
    } else if (signal !== null) {
      process.stderr.write(`[dev-studio] ${label} killed by signal ${signal}\n`);
      shutdown(1);
    }
  });
  children.push(child);
  return child;
}

process.stdout.write("[dev-studio] starting Aster Transpiler Studio...\n");
process.stdout.write("[dev-studio]   - Express server on http://127.0.0.1:3000\n");
process.stdout.write("[dev-studio]   - Vite dev UI   on http://127.0.0.1:5173\n");
process.stdout.write("[dev-studio] press Ctrl-C to stop\n");

// Start the Express Studio server (port 3000).
spawnChild("server", "npx", ["tsx", "src/server/StudioServer.ts"], {
  STUDIO_PORT: "3000",
});

// Start the Vite dev server (port 5173). Vite's `server.proxy` config
// in `vite.config.ts` forwards `/api/*` requests to the Express server.
spawnChild("ui", "npx", ["vite"]);
