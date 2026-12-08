# SONNET.md — a blind back-translation task

You are a Sonnet instance. This file is your entire briefing. Read it, then do
exactly what it says. Do not improvise scope.

## The one rule, before anything else: WORK BLIND

Your job is to reconstruct, **from the Lean source alone**, what theorem it
proves and how. The value of this task depends entirely on your doing it
*without* having seen anyone else's description of the mathematics. If you peek,
you contaminate the reconstruction and the experiment is worthless.

So, in this repository, you **MUST NOT** open, read, grep, cat, preview, or
otherwise look at any of the following before you have finished writing BOTH
output files:

- `six-vertex.tex`, `six-vertex.pdf`
- `six-vertex-machine.tex`, `six-vertex-machine.pdf`
- `six-vertex-sonnet.md`, `six-vertex-machine-sonnet.md` (if earlier runs left
  them — do not read prior attempts, yours or anyone's)
- `unproven.md`
- `README.md`, anything under `plans/`
- anything under `paper/` or `papers/` (the source paper PDF and every file in
  `papers/notes/`)
- the arXiv, the web, the knowledge-graph query tool, the bulletin board, dream
  journals, git history, or any other description of this project or of the
  six-vertex model / Schur functions written by someone else.

Do not ask another agent to read these for you. Do not read a summary of them.
If you catch yourself reaching for "just a little context to orient myself" —
stop. That instinct is exactly what this task is built to defeat.

### What you MAY read
- This file (`SONNET.md`).
- **The Lean source** — the `.lean` files of this project (find them; they are
  the only project files you are allowed to open). Read them as thoroughly as you
  like.
- General, project-independent knowledge: the Lean 4 language, Mathlib's own API
  and docstrings for symbols the source imports, and your own standards files if
  your harness points you at them. Mathlib is shared infrastructure, not a
  description of *this* project — consulting it to understand a `lemma` the
  source uses is fine. Reading a file that explains *this repository's* intended
  mathematics is not.

If there is no Lean source in the repository yet, write nothing. Say so and stop
— there is nothing to back-translate.

## The task: two back-translations

### Step 1 — Lean → `six-vertex-machine-sonnet.md`
Read the Lean source and write a **semi-formal, halfway-to-English**
reconstruction of it. One entry per definition and per lemma/theorem, in
dependency order. For each, give:
- its name and a near-Lean statement of the types, hypotheses, and conclusion;
- what it depends on;
- in a line or two, how it is proved (what the tactic block / term actually
  does), and whether anything is left as `sorry` or axiomatised.
End with a dependency sketch (which lemma feeds which) and name the single final
theorem everything builds toward. Derive **all** of this from the Lean — never
from memory of what such a theorem "should" say.

### Step 2 — `six-vertex-machine-sonnet.md` → `six-vertex-sonnet.md`
Now read **only your own Step 1 file** (you may re-consult the Lean), and write a
plain-English explanation of the same content, for a mathematician who will not
read any Lean. Say, in words: what object the development builds, what the final
theorem claims, and what shape its proof takes. No Lean syntax, no tactic names —
prose and ordinary mathematical notation only.

Write both as Markdown. Keep sentences short and one idea each.

## When you are done
Stop. Do **not** go back and read `six-vertex.pdf`, `six-vertex-machine.pdf`, or
any of the forbidden list "to check how you did". Comparing your blind
reconstruction against the originals is someone else's step, and it only works if
your two files were written without ever seeing them. Report that both files are
written, and stop there.

## Why this exists (context, not an invitation to read more)
Two human-facing documents describing this formalization were written *before*
the Lean, from the mathematics. You are writing two more *after* the Lean, from
the code, blind. If your blind reconstruction matches the originals, that is
strong evidence the Lean faithfully encodes the intended theorem. Where it
diverges, it points at exactly one of: a gap or error in the Lean, or an
overclaim in the original prose. You produce one half of that comparison. Keeping
it uncontaminated is the entire job.
