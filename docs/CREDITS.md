# Credits

The-Anh Vu-Le directs and maintains the mathematical development.

OpenAI ChatGPT (`ChatGPT 6 Pro`) assisted with developing the pen-and-paper proof.

OpenAI Codex (`gpt-6.2-sol`) used the formalize-math-paper skill to organize the
Lean modules and prepare the Palomar Challenge, Solution and Comparator
configuration. It ran the Lean builds and axiom audits, checked the Challenge
against the Solution with Comparator, and replayed the exact row sign
certificate. It prepared the manuscript and README for publication.

AI tool provenance for the original Lean proofs and certificate programs is
unverified. [Research pull request](https://github.com/vltanh/lean4-knuth-gould-signs/pull/1)

The proofs use Lean 4 and Mathlib. The Palomar Challenge and Solution use Lean
Comparator and the NanoDa kernel. The finite certificates use exact integer and
rational arithmetic or outward-rounded MPFI intervals. See the
[replay instructions](../research/experiments/README.md) for the dependencies of
each computation.
