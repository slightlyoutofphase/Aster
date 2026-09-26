/**
 * @file ManifestParser.ts
 * @module asterc.phase1_workspace.manifest_parser
 *
 * Dedicated parser for `package.manifest` files (Spec §14.6.1, Master Plan §7.1).
 *
 * A `package.manifest` file is a structural-record-esque declaration evaluated
 * by a dedicated manifest parser. It is explicitly NOT Aster source code, and
 * this parser is explicitly NOT related to the Phase 3 source-code parser
 * (Spec §14.6.1).
 *
 * The accepted grammar is a deliberately small JSON5-like subset:
 *
 * ```text
 * Manifest := '{' Field* '}'
 * Field    := Key ':' Value (',' | eof)
 * Key      := Ident | StringLit
 * Value    := StringLit | 'true' | 'false' | Array | Object
 * Array    := '[' (Value (',' Value)*)? ','? ']'
 * Object   := '{' (Field (',' Field)*)? ','? '}'
 * ```
 *
 * Comments may be `//` line comments or `/* ... * /` block comments. String
 * literals are double-quoted with backslash escapes (`\"`, `\\`, `\n`, `\t`,
 * `\r`, `\uXXXX`).
 *
 * The parser is total: it never throws. All failures are returned as a
 * {@link ManifestParseError} inside a `Result`. The diagnostic codes follow the
 * Spec §6 error taxonomy (E03xx for workspace / package errors).
 *
 * Ephemeral mode (Spec §14.6.4): when the compiler is invoked on a single
 * `.aster` file without a physical manifest, the parser synthesizes an
 * in-memory manifest via {@link synthesizeEphemeralManifest}. The synthesized
 * manifest is treated identically to a disk-backed manifest downstream.
 */

import { err, ok, type Result, notFound, type NotFound, type LookupResult } from "../common/Result";
import type { PackageManifest, MetaCapabilities } from "../driver/Workspace";

/**
 * A manifest parse error.
 *
 * Carries a diagnostic code (E03xx), a human-readable message, and the
 * 1-based line/column where the error was detected.
 */
export interface ManifestParseError {
  /** The Spec error code, e.g. `"E0307"` for malformed manifest syntax. */
  readonly code: string;
  /** Human-readable error message. */
  readonly message: string;
  /** 1-based line number where the error was detected. */
  readonly line: number;
  /** 1-based column number where the error was detected. */
  readonly column: number;
}

/**
 * A token emitted by the manifest tokenizer.
 *
 * Each token records the byte offset of its first character and the 1-based
 * line/column at which it begins. Whitespace and comments are skipped between
 * tokens.
 */
interface ManifestToken {
  /** The token discriminant. */
  readonly kind: ManifestTokenKind;
  /** The literal text of the token (or the parsed string value for strings). */
  readonly text: string;
  /** Byte offset of the token's first character in the source. */
  readonly offset: number;
  /** 1-based line of the token's first character. */
  readonly line: number;
  /** 1-based column of the token's first character. */
  readonly column: number;
}

/**
 * The token discriminants emitted by the manifest tokenizer.
 */
type ManifestTokenKind =
  | "lbrace" // {
  | "rbrace" // }
  | "lbracket" // [
  | "rbracket" // ]
  | "colon" // :
  | "comma" // ,
  | "string" // "..."
  | "ident" // unquoted identifier (also: true/false keywords)
  | "eof";

/**
 * The structural-record parser for `package.manifest`.
 *
 * Construct one parser per source string and call {@link ManifestParser.parse}.
 * The parser is single-use; the input string and cursor state are intentionally
 * instance fields (not module-globals) so concurrent parses are safe.
 */
class ManifestParser {
  /** The raw source text. */
  private readonly src: string;
  /** The current cursor position (byte offset into `src`). */
  private pos: number;
  /** The current 1-based line number. */
  private line: number;
  /** The current 1-based column number. */
  private column: number;

  /**
   * Construct a parser over `src`.
   *
   * @param src - The raw manifest source text.
   */
  public constructor(src: string) {
    this.src = src;
    this.pos = 0;
    this.line = 1;
    this.column = 1;
  }

  /**
   * Parse the source into a {@link PackageManifest}.
   *
   * @returns A `Result` of the manifest or a {@link ManifestParseError}.
   */
  public parse(): Result<PackageManifest, ManifestParseError> {
    const tokens: Result<readonly ManifestToken[], ManifestParseError> = this.tokenize();
    if (!tokens.ok) {
      return err<ManifestParseError, PackageManifest>(tokens.error);
    }
    const parser: TokenStreamParser = new TokenStreamParser(tokens.value);
    return parser.parseManifest();
  }

  /**
   * Tokenize the source into a list of {@link ManifestToken}s, skipping
   * whitespace and comments.
   *
   * @returns A `Result` of the tokens or a {@link ManifestParseError}.
   */
  private tokenize(): Result<readonly ManifestToken[], ManifestParseError> {
    const tokens: ManifestToken[] = [];
    while (true) {
      const skipped: Result<null, ManifestParseError> = this.skipTrivia();
      if (!skipped.ok) {
        return err<ManifestParseError, readonly ManifestToken[]>(skipped.error);
      }
      if (this.pos >= this.src.length) {
        tokens.push({
          kind: "eof",
          text: "",
          offset: this.pos,
          line: this.line,
          column: this.column,
        });
        break;
      }
      const ch: string = this.src[this.pos] ?? "";
      const startOffset: number = this.pos;
      const startLine: number = this.line;
      const startColumn: number = this.column;
      if (ch === "{") {
        this.advance();
        tokens.push({
          kind: "lbrace",
          text: ch,
          offset: startOffset,
          line: startLine,
          column: startColumn,
        });
      } else if (ch === "}") {
        this.advance();
        tokens.push({
          kind: "rbrace",
          text: ch,
          offset: startOffset,
          line: startLine,
          column: startColumn,
        });
      } else if (ch === "[") {
        this.advance();
        tokens.push({
          kind: "lbracket",
          text: ch,
          offset: startOffset,
          line: startLine,
          column: startColumn,
        });
      } else if (ch === "]") {
        this.advance();
        tokens.push({
          kind: "rbracket",
          text: ch,
          offset: startOffset,
          line: startLine,
          column: startColumn,
        });
      } else if (ch === ":") {
        this.advance();
        tokens.push({
          kind: "colon",
          text: ch,
          offset: startOffset,
          line: startLine,
          column: startColumn,
        });
      } else if (ch === ",") {
        this.advance();
        tokens.push({
          kind: "comma",
          text: ch,
          offset: startOffset,
          line: startLine,
          column: startColumn,
        });
      } else if (ch === '"') {
        const lit: Result<string, ManifestParseError> = this.readString();
        if (!lit.ok) {
          return err<ManifestParseError, readonly ManifestToken[]>(lit.error);
        }
        tokens.push({
          kind: "string",
          text: lit.value,
          offset: startOffset,
          line: startLine,
          column: startColumn,
        });
      } else if (isIdentStart(ch)) {
        let text: string = "";
        while (this.pos < this.src.length && isIdentPart(this.src[this.pos] ?? "")) {
          text += this.src[this.pos];
          this.advance();
        }
        tokens.push({
          kind: "ident",
          text,
          offset: startOffset,
          line: startLine,
          column: startColumn,
        });
      } else {
        return err<ManifestParseError, readonly ManifestToken[]>({
          code: "E0307",
          message: `unexpected character ${JSON.stringify(ch)} in manifest`,
          line: startLine,
          column: startColumn,
        });
      }
    }
    return ok<readonly ManifestToken[], ManifestParseError>(tokens);
  }

  /**
   * Skip whitespace and comments.
   *
   * @returns `ok(null)` on success, or an `err` if a malformed block comment
   *          was detected.
   */
  private skipTrivia(): Result<null, ManifestParseError> {
    while (this.pos < this.src.length) {
      const ch: string = this.src[this.pos] ?? "";
      if (ch === " " || ch === "\t" || ch === "\r") {
        this.advance();
      } else if (ch === "\n") {
        this.advance();
      } else if (ch === "/" && this.src[this.pos + 1] === "/") {
        // Line comment: skip until newline.
        while (this.pos < this.src.length && (this.src[this.pos] ?? "") !== "\n") {
          this.advance();
        }
      } else if (ch === "/" && this.src[this.pos + 1] === "*") {
        // Block comment: skip until `*/`. Block comments must be closed;
        // unterminated block comments are an error.
        this.advance();
        this.advance();
        let closed: boolean = false;
        while (this.pos < this.src.length) {
          const c: string = this.src[this.pos] ?? "";
          const n: string = this.src[this.pos + 1] ?? "";
          if (c === "*" && n === "/") {
            this.advance();
            this.advance();
            closed = true;
            break;
          }
          this.advance();
        }
        if (!closed) {
          return err<ManifestParseError, null>({
            code: "E0307",
            message: "unterminated block comment in manifest",
            line: this.line,
            column: this.column,
          });
        }
      } else {
        break;
      }
    }
    return ok<null, ManifestParseError>(null);
  }

  /**
   * Read a double-quoted string literal, applying backslash escapes.
   *
   * @returns The unescaped string value, or a parse error.
   */
  private readString(): Result<string, ManifestParseError> {
    // Consume the opening quote.
    this.advance();
    let value: string = "";
    while (this.pos < this.src.length) {
      const ch: string = this.src[this.pos] ?? "";
      if (ch === '"') {
        this.advance();
        return ok<string, ManifestParseError>(value);
      }
      if (ch === "\\") {
        this.advance();
        const esc: string = this.src[this.pos] ?? "";
        switch (esc) {
          case '"':
            value += '"';
            this.advance();
            break;
          case "\\":
            value += "\\";
            this.advance();
            break;
          case "/":
            value += "/";
            this.advance();
            break;
          case "n":
            value += "\n";
            this.advance();
            break;
          case "t":
            value += "\t";
            this.advance();
            break;
          case "r":
            value += "\r";
            this.advance();
            break;
          case "b":
            value += "\b";
            this.advance();
            break;
          case "f":
            value += "\f";
            this.advance();
            break;
          case "u": {
            this.advance();
            const hex: string = this.src.slice(this.pos, this.pos + 4);
            if (hex.length !== 4 || !/^[0-9a-fA-F]{4}$/.test(hex)) {
              return err<ManifestParseError, string>({
                code: "E0307",
                message: `invalid \\u escape sequence in manifest string`,
                line: this.line,
                column: this.column,
              });
            }
            const code: number = parseInt(hex, 16);
            value += String.fromCharCode(code);
            for (let i: number = 0; i < 4; i++) {
              this.advance();
            }
            break;
          }
          default:
            return err<ManifestParseError, string>({
              code: "E0307",
              message: `invalid escape sequence \\${esc} in manifest string`,
              line: this.line,
              column: this.column,
            });
        }
      } else if (ch === "\n") {
        return err<ManifestParseError, string>({
          code: "E0307",
          message: "unterminated string literal in manifest (newline before closing quote)",
          line: this.line,
          column: this.column,
        });
      } else {
        value += ch;
        this.advance();
      }
    }
    return err<ManifestParseError, string>({
      code: "E0307",
      message: "unterminated string literal in manifest",
      line: this.line,
      column: this.column,
    });
  }

  /**
   * Advance the cursor by one character, updating line/column counters.
   */
  private advance(): void {
    const ch: string = this.src[this.pos] ?? "";
    this.pos += 1;
    if (ch === "\n") {
      this.line += 1;
      this.column = 1;
    } else {
      this.column += 1;
    }
  }
}

/**
 * Whether `ch` may begin an unquoted manifest identifier.
 *
 * Identifiers follow a permissive ASCII rule: letters, underscore, and `$`.
 * Digits may not begin an identifier but may continue one.
 *
 * @param ch - The character to test.
 * @returns `true` iff `ch` may begin an unquoted identifier.
 */
function isIdentStart(ch: string): boolean {
  return /^[A-Za-z_$]$/.test(ch);
}

/**
 * Whether `ch` may continue an unquoted manifest identifier.
 *
 * @param ch - The character to test.
 * @returns `true` iff `ch` may continue an unquoted identifier.
 */
function isIdentPart(ch: string): boolean {
  return /^[A-Za-z0-9_$]$/.test(ch);
}

/**
 * The recursive-descent parser over a stream of {@link ManifestToken}s.
 *
 * Emits an untyped intermediate structure (JSON-like) first, then validates it
 * against the {@link PackageManifest} schema in a separate pass. The two-phase
 * design keeps the parser shape compact and the validator's error messages
 * precise.
 */
class TokenStreamParser {
  /** The tokens, in order. */
  private readonly tokens: readonly ManifestToken[];
  /** The current token index. */
  private pos: number;

  /**
   * Construct a `TokenStreamParser`.
   *
   * @param tokens - The token list (must end with an `eof` token).
   */
  public constructor(tokens: readonly ManifestToken[]) {
    this.tokens = tokens;
    this.pos = 0;
  }

  /**
   * Parse the entire manifest.
   *
   * @returns A `Result` of the manifest or a {@link ManifestParseError}.
   */
  public parseManifest(): Result<PackageManifest, ManifestParseError> {
    const root: Result<JsonValue, ManifestParseError> = this.parseValue();
    if (!root.ok) {
      return err<ManifestParseError, PackageManifest>(root.error);
    }
    if (root.value.kind !== "object") {
      return err<ManifestParseError, PackageManifest>({
        code: "E0307",
        message: "package.manifest root must be an object",
        line: 1,
        column: 1,
      });
    }
    const eof: ManifestToken = this.peek();
    if (eof.kind !== "eof") {
      return err<ManifestParseError, PackageManifest>({
        code: "E0307",
        message: `unexpected trailing content in manifest after line ${eof.line}`,
        line: eof.line,
        column: eof.column,
      });
    }
    return validateManifestRecord(root.value);
  }

  /**
   * Parse a single value: string, boolean, array, or object.
   *
   * @returns A `Result` of the parsed value, or a parse error.
   */
  private parseValue(): Result<JsonValue, ManifestParseError> {
    const tok: ManifestToken = this.peek();
    switch (tok.kind) {
      case "string":
        this.advance();
        return ok<JsonValue, ManifestParseError>({ kind: "string", value: tok.text });
      case "ident": {
        this.advance();
        if (tok.text === "true") {
          return ok<JsonValue, ManifestParseError>({ kind: "boolean", value: true });
        }
        if (tok.text === "false") {
          return ok<JsonValue, ManifestParseError>({ kind: "boolean", value: false });
        }
        if (tok.text === "null") {
          return ok<JsonValue, ManifestParseError>({ kind: "null" });
        }
        return err<ManifestParseError, JsonValue>({
          code: "E0307",
          message: `unexpected identifier ${JSON.stringify(tok.text)} (expected string, true, false, or null)`,
          line: tok.line,
          column: tok.column,
        });
      }
      case "lbracket":
        return this.parseArray();
      case "lbrace":
        return this.parseObject();
      case "rbrace":
      case "rbracket":
      case "colon":
      case "comma":
      case "eof":
        return err<ManifestParseError, JsonValue>({
          code: "E0307",
          message: `expected value, found ${tokenDescription(tok)}`,
          line: tok.line,
          column: tok.column,
        });
      default:
        return err<ManifestParseError, JsonValue>({
          code: "E0307",
          message: `unhandled manifest token kind`,
          line: tok.line,
          column: tok.column,
        });
    }
  }

  /**
   * Parse an array value: `[ value, value, ... ]` (trailing comma allowed).
   *
   * @returns A `Result` of the parsed array, or a parse error.
   */
  private parseArray(): Result<JsonValue, ManifestParseError> {
    const open: ManifestToken = this.advance(); // consume `[`
    const items: JsonValue[] = [];
    while (true) {
      const tok: ManifestToken = this.peek();
      if (tok.kind === "rbracket") {
        this.advance();
        return ok<JsonValue, ManifestParseError>({ kind: "array", items });
      }
      if (tok.kind === "eof") {
        return err<ManifestParseError, JsonValue>({
          code: "E0307",
          message: "unterminated array in manifest (missing `]`)",
          line: open.line,
          column: open.column,
        });
      }
      const value: Result<JsonValue, ManifestParseError> = this.parseValue();
      if (!value.ok) {
        return err<ManifestParseError, JsonValue>(value.error);
      }
      items.push(value.value);
      const sep: ManifestToken = this.peek();
      if (sep.kind === "comma") {
        this.advance();
        continue;
      }
      if (sep.kind === "rbracket") {
        this.advance();
        return ok<JsonValue, ManifestParseError>({ kind: "array", items });
      }
      return err<ManifestParseError, JsonValue>({
        code: "E0307",
        message: `expected ',' or ']' in array, found ${tokenDescription(sep)}`,
        line: sep.line,
        column: sep.column,
      });
    }
  }

  /**
   * Parse an object value: `{ key: value, key: value, ... }` (trailing comma
   * allowed; keys may be unquoted identifiers or string literals).
   *
   * @returns A `Result` of the parsed object, or a parse error.
   */
  private parseObject(): Result<JsonValue, ManifestParseError> {
    const open: ManifestToken = this.advance(); // consume `{`
    const fields: Array<{ key: string; value: JsonValue }> = [];
    while (true) {
      const tok: ManifestToken = this.peek();
      if (tok.kind === "rbrace") {
        this.advance();
        return ok<JsonValue, ManifestParseError>({ kind: "object", fields });
      }
      if (tok.kind === "eof") {
        return err<ManifestParseError, JsonValue>({
          code: "E0307",
          message: "unterminated object in manifest (missing `}`)",
          line: open.line,
          column: open.column,
        });
      }
      // Parse the key.
      let key: string;
      if (tok.kind === "string") {
        this.advance();
        key = tok.text;
      } else if (tok.kind === "ident") {
        this.advance();
        key = tok.text;
      } else {
        return err<ManifestParseError, JsonValue>({
          code: "E0307",
          message: `expected object key, found ${tokenDescription(tok)}`,
          line: tok.line,
          column: tok.column,
        });
      }
      const colon: ManifestToken = this.peek();
      if (colon.kind !== "colon") {
        return err<ManifestParseError, JsonValue>({
          code: "E0307",
          message: `expected ':' after key ${JSON.stringify(key)}, found ${tokenDescription(colon)}`,
          line: colon.line,
          column: colon.column,
        });
      }
      this.advance(); // consume ':'
      const value: Result<JsonValue, ManifestParseError> = this.parseValue();
      if (!value.ok) {
        return err<ManifestParseError, JsonValue>(value.error);
      }
      fields.push({ key, value: value.value });
      const sep: ManifestToken = this.peek();
      if (sep.kind === "comma") {
        this.advance();
        continue;
      }
      if (sep.kind === "rbrace") {
        this.advance();
        return ok<JsonValue, ManifestParseError>({ kind: "object", fields });
      }
      return err<ManifestParseError, JsonValue>({
        code: "E0307",
        message: `expected ',' or '}' in object, found ${tokenDescription(sep)}`,
        line: sep.line,
        column: sep.column,
      });
    }
  }

  /**
   * Peek at the current token without consuming it.
   *
   * @returns The current token.
   */
  private peek(): ManifestToken {
    const tok: ManifestToken | undefined = this.tokens[this.pos];
    if (tok === undefined) {
      // Defensive: should never happen because the tokenizer always emits an
      // `eof` sentinel at the end. Return the EOF sentinel if we somehow ran
      // past it.
      return { kind: "eof", text: "", offset: 0, line: 1, column: 1 };
    }
    return tok;
  }

  /**
   * Consume and return the current token.
   *
   * @returns The consumed token.
   */
  private advance(): ManifestToken {
    const tok: ManifestToken = this.peek();
    this.pos += 1;
    return tok;
  }
}

/**
 * The untyped JSON-like intermediate representation.
 *
 * Used between the syntactic parse pass and the schema validation pass.
 */
type JsonValue =
  | { readonly kind: "string"; readonly value: string }
  | { readonly kind: "boolean"; readonly value: boolean }
  | { readonly kind: "null" }
  | { readonly kind: "array"; readonly items: readonly JsonValue[] }
  | {
      readonly kind: "object";
      readonly fields: ReadonlyArray<{ readonly key: string; readonly value: JsonValue }>;
    };

/**
 * Render a {@link ManifestToken} as a short human-readable description for use
 * in parse-error messages.
 *
 * @param tok - The token to describe.
 * @returns A short description (e.g. `"','"`, `"string"`, `"identifier 'name'"`).
 */
function tokenDescription(tok: ManifestToken): string {
  switch (tok.kind) {
    case "lbrace":
      return "'{'";
    case "rbrace":
      return "'}'";
    case "lbracket":
      return "'['";
    case "rbracket":
      return "']'";
    case "colon":
      return "':'";
    case "comma":
      return "','";
    case "string":
      return "string literal";
    case "ident":
      return `identifier '${tok.text}'`;
    case "eof":
      return "end of file";
    default:
      return "<unknown token>";
  }
}

/**
 * Validate a parsed {@link JsonValue} of kind `"object"` against the
 * {@link PackageManifest} schema (Spec §14.6.1).
 *
 * Required fields: `name`, `version`, `target`, `modules`, `dependencies`,
 * `meta_capabilities`. The `hash` field is optional; it is left unset when
 * computing the manifest via `aster pkg lock` prior to stamping.
 *
 * @param obj - The parsed object value.
 * @returns A `Result` of the validated manifest, or a {@link ManifestParseError}.
 */
function validateManifestRecord(
  obj: JsonValue & { readonly kind: "object" },
): Result<PackageManifest, ManifestParseError> {
  // Duplicate keys are LOUD E0307s, not first-write-wins
  // silent dedup — a duplicated key means the author believes two
  // different things about the package (e.g. two `hash` fields), and
  // silently picking one is exactly the ambiguity a manifest exists
  // to prevent.
  const fields: Map<string, JsonValue> = new Map();
  for (const f of obj.fields) {
    if (fields.has(f.key)) {
      return err<ManifestParseError, PackageManifest>({
        code: "E0307",
        message: `manifest has a duplicate field \`${f.key}\``,
        line: 1,
        column: 1,
      });
    }
    fields.set(f.key, f.value);
  }
  // Unknown fields are LOUD E0307s, never accepted silently. The
  // manifest schema (Spec §14.6.1) is closed: a misspelled field name
  // (e.g. `depedencies`) must produce a diagnostic naming the unknown key,
  // because silently dropping it hides the author's intent behind a
  // misleading required-field error, and silently accepting an unrecognized
  // key hides configuration drift.
  const KNOWN_MANIFEST_FIELDS: ReadonlySet<string> = new Set([
    "name",
    "hash",
    "version",
    "target",
    "modules",
    "dependencies",
    "meta_capabilities",
  ]);
  for (const f of obj.fields) {
    if (!KNOWN_MANIFEST_FIELDS.has(f.key)) {
      return err<ManifestParseError, PackageManifest>({
        code: "E0307",
        message: `manifest has an unknown field \`${f.key}\` (known fields: ${Array.from(KNOWN_MANIFEST_FIELDS).join(", ")})`,
        line: 1,
        column: 1,
      });
    }
  }

  const nameValue: JsonValue | undefined = fields.get("name");
  if (nameValue === undefined || nameValue.kind !== "string") {
    return err<ManifestParseError, PackageManifest>({
      code: "E0307",
      message: "manifest field `name` is missing or not a string",
      line: 1,
      column: 1,
    });
  }
  const name: string = nameValue.value;

  const hashValue: JsonValue | undefined = fields.get("hash");
  let hash: string | null = null;
  if (hashValue !== undefined) {
    if (hashValue.kind !== "string") {
      return err<ManifestParseError, PackageManifest>({
        code: "E0307",
        message: "manifest field `hash` must be a string",
        line: 1,
        column: 1,
      });
    }
    hash = hashValue.value;
  }

  const versionValue: JsonValue | undefined = fields.get("version");
  if (versionValue === undefined || versionValue.kind !== "string") {
    return err<ManifestParseError, PackageManifest>({
      code: "E0307",
      message: "manifest field `version` is missing or not a string",
      line: 1,
      column: 1,
    });
  }
  const version: string = versionValue.value;

  const targetValue: JsonValue | undefined = fields.get("target");
  if (targetValue === undefined || targetValue.kind !== "string") {
    return err<ManifestParseError, PackageManifest>({
      code: "E0307",
      message: "manifest field `target` is missing or not a string",
      line: 1,
      column: 1,
    });
  }
  if (targetValue.value !== "library" && targetValue.value !== "executable") {
    return err<ManifestParseError, PackageManifest>({
      code: "E0307",
      message: `manifest field \`target\` must be "library" or "executable", got ${JSON.stringify(targetValue.value)}`,
      line: 1,
      column: 1,
    });
  }
  const target: "library" | "executable" = targetValue.value;

  const modulesValue: JsonValue | undefined = fields.get("modules");
  if (modulesValue === undefined || modulesValue.kind !== "array") {
    return err<ManifestParseError, PackageManifest>({
      code: "E0307",
      message: "manifest field `modules` is missing or not an array",
      line: 1,
      column: 1,
    });
  }
  const modules: string[] = [];
  for (const item of modulesValue.items) {
    if (item.kind !== "string") {
      return err<ManifestParseError, PackageManifest>({
        code: "E0307",
        message: "manifest field `modules` must be an array of strings",
        line: 1,
        column: 1,
      });
    }
    modules.push(item.value);
  }

  const depsValue: JsonValue | undefined = fields.get("dependencies");
  if (depsValue === undefined || depsValue.kind !== "object") {
    return err<ManifestParseError, PackageManifest>({
      code: "E0307",
      message: "manifest field `dependencies` is missing or not an object",
      line: 1,
      column: 1,
    });
  }
  const dependencies: Map<string, { readonly version: string; readonly hash: string }> = new Map();
  const KNOWN_DEPENDENCY_FIELDS: ReadonlySet<string> = new Set(["version", "hash"]);
  for (const depField of depsValue.fields) {
    if (dependencies.has(depField.key)) {
      return err<ManifestParseError, PackageManifest>({
        code: "E0307",
        message: `manifest has a duplicate dependency \`${depField.key}\``,
        line: 1,
        column: 1,
      });
    }
    if (depField.value.kind !== "object") {
      return err<ManifestParseError, PackageManifest>({
        code: "E0307",
        message: `dependency ${JSON.stringify(depField.key)} must be an object`,
        line: 1,
        column: 1,
      });
    }
    const depObj: ReadonlyArray<{ readonly key: string; readonly value: JsonValue }> =
      depField.value.fields;
    const versionField: { readonly key: string; readonly value: JsonValue } | undefined =
      depObj.find((f) => f.key === "version");
    if (versionField === undefined || versionField.value.kind !== "string") {
      return err<ManifestParseError, PackageManifest>({
        code: "E0307",
        message: `dependency ${JSON.stringify(depField.key)} is missing string field \`version\``,
        line: 1,
        column: 1,
      });
    }
    const hashField: { readonly key: string; readonly value: JsonValue } | undefined = depObj.find(
      (f) => f.key === "hash",
    );
    if (hashField === undefined || hashField.value.kind !== "string") {
      return err<ManifestParseError, PackageManifest>({
        code: "E0307",
        message: `dependency ${JSON.stringify(depField.key)} is missing string field \`hash\``,
        line: 1,
        column: 1,
      });
    }
    dependencies.set(depField.key, {
      version: versionField.value.value,
      hash: hashField.value.value,
    });
    for (const depSubField of depObj) {
      if (!KNOWN_DEPENDENCY_FIELDS.has(depSubField.key)) {
        return err<ManifestParseError, PackageManifest>({
          code: "E0307",
          message: `dependency ${JSON.stringify(depField.key)} has an unknown field \`${depSubField.key}\` (known fields: version, hash)`,
          line: 1,
          column: 1,
        });
      }
    }
  }

  const capsValue: JsonValue | undefined = fields.get("meta_capabilities");
  if (capsValue === undefined || capsValue.kind !== "object") {
    return err<ManifestParseError, PackageManifest>({
      code: "E0307",
      message: "manifest field `meta_capabilities` is missing or not an object",
      line: 1,
      column: 1,
    });
  }
  const capsObj: ReadonlyArray<{ readonly key: string; readonly value: JsonValue }> =
    capsValue.fields;
  const readEnvField: { readonly key: string; readonly value: JsonValue } | undefined =
    capsObj.find((f) => f.key === "read_env");
  if (readEnvField === undefined || readEnvField.value.kind !== "boolean") {
    return err<ManifestParseError, PackageManifest>({
      code: "E0307",
      message: "manifest field `meta_capabilities.read_env` is missing or not a boolean",
      line: 1,
      column: 1,
    });
  }
  const fsField: { readonly key: string; readonly value: JsonValue } | undefined = capsObj.find(
    (f) => f.key === "filesystem",
  );
  if (fsField === undefined || fsField.value.kind !== "boolean") {
    return err<ManifestParseError, PackageManifest>({
      code: "E0307",
      message: "manifest field `meta_capabilities.filesystem` is missing or not a boolean",
      line: 1,
      column: 1,
    });
  }
  const netField: { readonly key: string; readonly value: JsonValue } | undefined = capsObj.find(
    (f) => f.key === "network",
  );
  if (netField === undefined || netField.value.kind !== "boolean") {
    return err<ManifestParseError, PackageManifest>({
      code: "E0307",
      message: "manifest field `meta_capabilities.network` is missing or not a boolean",
      line: 1,
      column: 1,
    });
  }
  const metaCapabilities: MetaCapabilities = {
    readEnv: readEnvField.value.value,
    filesystem: fsField.value.value,
    network: netField.value.value,
  };
  const KNOWN_CAPABILITY_FIELDS: ReadonlySet<string> = new Set([
    "read_env",
    "filesystem",
    "network",
  ]);
  const seenCapabilityFields: Set<string> = new Set();
  for (const capField of capsObj) {
    if (seenCapabilityFields.has(capField.key)) {
      return err<ManifestParseError, PackageManifest>({
        code: "E0307",
        message: `manifest field \`meta_capabilities\` has a duplicate field \`${capField.key}\``,
        line: 1,
        column: 1,
      });
    }
    seenCapabilityFields.add(capField.key);
    if (!KNOWN_CAPABILITY_FIELDS.has(capField.key)) {
      return err<ManifestParseError, PackageManifest>({
        code: "E0307",
        message: `manifest field \`meta_capabilities\` has an unknown field \`${capField.key}\` (known fields: read_env, filesystem, network)`,
        line: 1,
        column: 1,
      });
    }
  }

  return ok<PackageManifest, ManifestParseError>({
    name,
    hash,
    version,
    target,
    modules,
    dependencies,
    metaCapabilities,
  });
}

/**
 * Parse a `package.manifest` source string into a {@link PackageManifest}.
 *
 * This is the primary entry point for the manifest parser. It is total: it
 * never throws, returning all failures as a {@link ManifestParseError} inside
 * the `Result`.
 *
 * @param src - The raw manifest source text.
 * @returns A `Result` of the manifest or a {@link ManifestParseError}.
 */
export function parseManifest(src: string): Result<PackageManifest, ManifestParseError> {
  return new ManifestParser(src).parse();
}

/**
 * Optional CLI capability overrides for an ephemeral package boundary
 * (Spec §14.6.4 / Phase 9 item 3). Only applied to single-file scripts —
 * never to physical `package.manifest` packages.
 */
export interface EphemeralMetaCapabilityOverrides {
  /** Grant `read_env` when `--allow-meta-read-env` is set. */
  readonly allowMetaReadEnv?: boolean;
  /** Grant `filesystem` when `--allow-meta-filesystem` is set. */
  readonly allowMetaFilesystem?: boolean;
  /** Grant `network` when `--allow-meta-network` is set. */
  readonly allowMetaNetwork?: boolean;
}

/**
 * Synthesize an ephemeral {@link PackageManifest} for a single-file script
 * (Spec §14.6.4).
 *
 * When the compiler is invoked directly on a single `.aster` file, no physical
 * `package.manifest` exists. The compiler synthesizes an ephemeral manifest in
 * memory:
 *  - `name` = the file's basename (without extension)
 *  - `modules` = `[basename]`
 *  - All `meta_capabilities = false` unless CLI `--allow-meta-*` overrides
 *    are supplied (Phase 9 item 3)
 *  - No dependencies (ephemeral scripts may only import from `core` and `std`)
 *  - `hash` = `null` (computed by the {@link SriValidator} from the file's
 *    UTF-8 bytes)
 *
 * @param basename - The file's basename (without extension), e.g. `"script"`.
 * @param overrides - Optional CLI `--allow-meta-*` bits (ephemeral root only).
 * @returns The synthesized ephemeral manifest.
 */
export function synthesizeEphemeralManifest(
  basename: string,
  overrides: EphemeralMetaCapabilityOverrides = {},
): PackageManifest {
  // Spec §14.6.4 Zero-Trust: defaults all false; CLI flags may open bits
  // only on this ephemeral boundary (Phase 9 item 3).
  const caps: MetaCapabilities = {
    readEnv: overrides.allowMetaReadEnv === true,
    filesystem: overrides.allowMetaFilesystem === true,
    network: overrides.allowMetaNetwork === true,
  };
  return {
    name: basename,
    hash: null,
    version: "0.0.0",
    target: "executable",
    modules: [basename],
    dependencies: new Map(),
    metaCapabilities: caps,
  };
}

/**
 * Return the raw structural bytes of a manifest with the `hash` field's value
 * replaced by the empty string (Spec §14.6.5: "explicitly excluding the hash
 * field's own value to prevent recursive impossibility").
 *
 * Used by the {@link SriValidator} when computing the Package Identity Hash.
 * The replacement is byte-for-byte: only the value of the TOP-LEVEL `hash`
 * field is blanked; all other bytes (including whitespace, comments, field
 * ordering, AND nested dependency `hash` fields inside `dependencies: { ... }`)
 * are preserved verbatim.
 *
 * Per §14.6.5, only the package's OWN `hash` field is excluded from the
 * identity hash computation. Nested dependency hashes (which record the
 * parent's recorded hash for each dependency) MUST be included so that a
 * change to a dependency's hash contributes to the parent's identity.
 *
 * @param manifestRaw - The raw bytes of the `package.manifest` file.
 * @returns The structural bytes with the top-level `hash` value blanked.
 */
export function stripHashValueForSri(manifestRaw: Uint8Array): Uint8Array {
  const text: string = Buffer.from(manifestRaw).toString("utf8");
  const range: LookupResult<HashValueRange> = findTopLevelHashValueRange(text);
  if (!range.ok) {
    return manifestRaw;
  }
  const valueRange: HashValueRange = range.value;
  // Blank only the value between the quotes, preserving the quotes and
  // everything else verbatim.
  const blanked: string =
    text.slice(0, valueRange.valueStart) + "" + text.slice(valueRange.valueEnd);
  return Buffer.from(blanked, "utf8");
}

/**
 * The byte range of a `hash` field's string value (between the quotes),
 * used by {@link stripHashValueForSri} and the CLI's hash updater.
 */
export interface HashValueRange {
  /** The start index of the value content (just after the opening `"`). */
  readonly valueStart: number;
  /** The end index of the value content (just before the closing `"`). */
  readonly valueEnd: number;
}

/**
 * Find the byte range of the TOP-LEVEL `hash` field's string value in a
 * manifest text. Only the `hash` field at brace depth 0 (the manifest's
 * root object) is matched; nested `hash` fields inside `dependencies: { ... }`
 * are skipped.
 *
 * The manifest format is JSON5-like: keys may be quoted (`"hash"`) or
 * unquoted (`hash`), and the value is a double-quoted string. This scanner
 * tracks brace depth to identify top-level fields, then matches the `hash`
 * key followed by `:` and a quoted string value.
 *
 * @param text - The manifest text.
 * @returns `LookupResult<HashValueRange>` — succeeds with the value range
 *   if a top-level `hash` field exists, or fails with `NotFound` otherwise.
 */
export function findTopLevelHashValueRange(text: string): LookupResult<HashValueRange> {
  let depth: number = 0;
  let i: number = 0;
  const len: number = text.length;
  while (i < len) {
    const ch: string = text[i]!;
    // Track brace depth (skip strings so braces inside strings don't
    // affect depth).
    if (ch === '"') {
      // Skip the string literal.
      i += 1;
      while (i < len) {
        if (text[i] === "\\") {
          i += 2;
          continue;
        }
        if (text[i] === '"') {
          i += 1;
          break;
        }
        i += 1;
      }
      continue;
    }
    if (ch === "{") {
      depth += 1;
      i += 1;
      continue;
    }
    if (ch === "}") {
      depth -= 1;
      i += 1;
      continue;
    }
    // Only attempt to match `hash:` at depth 1 (the manifest root object's
    // direct fields). Depth 0 is outside any object; depth > 1 is inside
    // a nested block (e.g. a dependency entry).
    if (depth === 1) {
      // Match `hash` key (optionally quoted) followed by `:` and a quoted
      // string value. The key must be a word-boundary-delimited token so
      // we don't match `other_hash:` or `hashalgo:`.
      const hashKeyMatch: RegExpMatchArray | null = text
        .slice(i)
        .match(/^"?hash"?\s*:\s*"([^"]*)"/);
      if (hashKeyMatch !== null && hashKeyMatch[1] !== undefined) {
        const fullMatch: string = hashKeyMatch[0];
        const valueContent: string = hashKeyMatch[1];
        // The value start is after the opening quote of the value.
        // Find the opening quote position within the full match.
        const firstQuoteAfterColon: number = fullMatch.indexOf('"', fullMatch.indexOf(":"));
        const valueStart: number = i + firstQuoteAfterColon + 1;
        const valueEnd: number = valueStart + valueContent.length;
        return ok<HashValueRange, NotFound>({ valueStart, valueEnd });
      }
    }
    i += 1;
  }
  return notFound<HashValueRange>();
}
