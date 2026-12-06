# Vendored third-party libraries

Copied verbatim from npm packages so the web UI works offline with no build step.

| Library | Version | Files | License |
|---|---|---|---|
| [mermaid](https://github.com/mermaid-js/mermaid) | 11.17.2 | `mermaid/mermaid.min.js` | MIT (`mermaid/LICENSE`) |
| [marked](https://github.com/markedjs/marked) | 18.4.0 | `marked/marked.umd.js` | MIT (`marked/LICENSE`) |
| [DOMPurify](https://github.com/cure53/DOMPurify) | 3.5.1 | `dompurify/purify.min.js` | Apache-2.0 OR MPL-2.0 (`dompurify/LICENSE`) |
| [CodeMirror 5](https://codemirror.net/5/) | 5.65.21 | `codemirror/codemirror.{js,css}`, selected `codemirror/addon/*` | MIT (`codemirror/LICENSE`) |

To update: `npm i --prefix <tmpdir> mermaid@11 marked dompurify codemirror@5` and copy the files above.
