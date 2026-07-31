// eslint.config.js
import js from "@eslint/js";
import tseslint from "typescript-eslint";

// Define a local plugin containing the custom comment check
const localRulesPlugin = {
  rules: {
    "no-lazy-llm-comments": {
      meta: {
        type: "problem",
        docs: {
          description: "Detect and ban specific lazy LLM comment terms.",
        },
        schema: [], // No configuration options required
      },
      create(context) {
        const terms = [
          "historical",
          "heuristic",
          "in a real",
          "in a full",
          "in a complete",
          "in a complete impl",
          "for this milestone",
          "at the moment",
          "fake",
          "test name",
          "in prod",
          "in a prod",
          "sample",
          "example",
          "rough",
          "simple",
          "basic",
          "eslint-disable",
          "in a full implementation",
          "in a real implementation",
          "in a real impl",
          "in a full impl",
          "in an actual",
          "in an actual impl",
          "in an actual implementation",
          "normally",
          "for the purposes of",
          "proof-of-concept",
          "proof of concept",
          "in this environment",
          "other cases",
          "more cases",
          "there would be",
          "simplicity",
          "simplified",
          "simplistic",
          "we would",
          "later",
          "todo",
          "mock",
          "simulate",
          "demonstration",
          "demonstrative",
          "demo",
          "brevity",
          "for brevity",
          "for know",
          "for now",
          "omitted",
          "left as an exercise",
          "implement later",
          "pretend",
          "simulator",
          "sim",
          "ignore",
          "ignored",
          "LLVM",
        ];

        // Safely escape special regex characters in terms using new RegExp to avoid slash escapes
        const escapedTerms = terms.map((term) =>
          term.replace(new RegExp("[-/\\\\^$*+?.()|[\\]{}]", "g"), "\\$&"),
        );
        // Build regex with word boundaries (handling space-separated phrases safely)
        const regex = new RegExp(`(?:\\b|\\s)(${escapedTerms.join("|")})(?:\\b|\\s)`, "i");

        return {
          Program() {
            const comments = context.sourceCode.getAllComments();
            for (const comment of comments) {
              if (regex.test(comment.value)) {
                context.report({
                  loc: comment.loc,
                  message:
                    "Lazy LLM comments are strictly prohibited. The code this comment refers to is almost certainly **NOT** correct, **NOT** complete, and **NOT** properly conformant with the `./AsterToCTranspilerImplementationMasterPlan.md` project plan. **ALL** functionality **MUST** at **ALL TIMES WITH NO EXCEPTIONS** be fully implemented without any shortcuts taken or omissions of mandated requirements in strict accordance with `./AsterToCTranspilerImplementationMasterPlan`.",
                });
              }
            }
          },
        };
      },
    },
  },
};

export default tseslint.config(
  // 1. Global Ignores
  {
    ignores: [
      "dist/",
      "node_modules/",
      "scripts/",
      "skills/",
      "tool-results/",
      "patch.ts",
      "refactor.ts",
      "eslint.config.js",
    ],
  },
  // 2. Base Recommended configs
  js.configs.recommended,
  ...tseslint.configs.recommendedTypeChecked,

  // 3. Custom Project-level configuration and overrides
  {
    plugins: {
      "local-rules": localRulesPlugin,
    },
    languageOptions: {
      parserOptions: {
        projectService: true,
        tsconfigRootDir: import.meta.dirname,
      },
    },
    rules: {
      // === BAN EMPTY IF, FUNCTIONS, AND CATCH BLOCKS ===
      "no-restricted-syntax": [
        "error",
        {
          selector: "IfStatement > BlockStatement[body.length=0]",
          message:
            "Empty if/else blocks are not allowed. ALL functionality MUST be fully implemented in direct accordance with what the project plan mandates.",
        },
        {
          selector: "IfStatement > EmptyStatement",
          message:
            "Empty statements in if/else conditions are not allowed. ALL functionality MUST be fully implemented in direct accordance with what the project plan mandates.",
        },
        {
          selector: ":function[body.type='BlockStatement'][body.body.length=0]",
          message:
            "Empty function bodies are not allowed. ALL functionality must be fully implemented in direct accordance with what the project plan mandates.",
        },
        {
          selector: "CatchClause > BlockStatement[body.length=0]",
          message:
            "Empty catch blocks are not allowed. ALL functionality MUST be fully implemented in direct accordance with what the project plan mandates. Hiding errors is strictly prohibited.",
        },

        // === BAN EXCEPTIONS (ENFORCE RESULT TYPE) ===
        {
          selector: "ThrowStatement",
          message:
            "Throwing exceptions is strictly prohibited. As mandated by the project plan (Section 1.3), ALL fallible functions MUST return a Result<T, DiagnosticError> type rather than throwing.",
        },

        // === BAN C-STYLE ERROR SENTINELS (FORCE RESULT TYPE) ===
        {
          selector: "ReturnStatement > Literal[value=null]",
          message:
            "Returning 'null' as an error sentinel is prohibited. Fallible functions MUST return a Result<T, E> type as mandated by the project plan.",
        },
        {
          selector: "ReturnStatement > Identifier[name='undefined']",
          message:
            "Returning 'undefined' as an error sentinel is prohibited. Fallible functions MUST return a Result<T, E> type as mandated by the project plan.",
        },
        {
          selector: "ReturnStatement > Identifier[name='NONE']",
          message:
            "Returning 'NONE' (which is nothing but aliased 'null') as an error sentinel is prohibited. Fallible functions MUST return a Result<T, E> type as mandated by the project plan.",
        },
      ],

      // === BAN LAZY LLM COMMENTS WITH CUSTOM MESSAGE ===
      "local-rules/no-lazy-llm-comments": "error",

      // === BAN DUPLICATE CASE ===
      "no-duplicate-case": "error",

      // === ANY-RELATED RULES (NO ANY ALLOWED) ===
      "@typescript-eslint/no-explicit-any": "error",
      "@typescript-eslint/no-unsafe-assignment": "error",
      "@typescript-eslint/no-unsafe-call": "error",
      "@typescript-eslint/no-unsafe-member-access": "error",
      "@typescript-eslint/no-unsafe-return": "error",
      "@typescript-eslint/no-unsafe-argument": "error",

      // === ENFORCE EXHAUSTIVE CHECKING ===
      "@typescript-eslint/switch-exhaustiveness-check": "error",

      // Disable the old throw rules since we ban throwing entirely via no-restricted-syntax
      "no-throw-literal": "off",
      "@typescript-eslint/only-throw-error": "off",

      // Strict comment overrides
      "@typescript-eslint/ban-ts-comment": [
        "error",
        {
          "ts-expect-error": "allow-with-description",
          "ts-ignore": true,
          "ts-nocheck": true,
          "ts-check": true,
          minimumDescriptionLength: 25,
        },
      ],
    },
  },
);
