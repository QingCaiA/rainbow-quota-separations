# Authorship, provenance and licences

QingCaiA, 13 December 2026. OpenAI Codex contributed the mathematical arguments, Lean implementation, literature checks, verification and exposition. The author account sets the release terms. This is an AI-assisted research note without peer review.

* The Lean files, build configuration and verification scripts are provided under the [MIT License](LICENSE).
* The article, README files, illustration, claim map, prior-work review and explanatory material are © 2026 QingCaiA under [Creative Commons Attribution 4.0 International](https://creativecommons.org/licenses/by/4.0/). Attribute *Four edges separate rainbow quota thresholds*, QingCaiA, [repository](https://github.com/QingCaiA/rainbow-quota-separations), with OpenAI Codex assistance. Link the licence and indicate changes.

## Reused proofs

[QingCaiA, rainbow-book-quotas, 63770dba3aa99f14d206d3d3ae99503dfb4b5ed1](https://github.com/QingCaiA/rainbow-book-quotas/tree/63770dba3aa99f14d206d3d3ae99503dfb4b5ed1) supplies its 49 library files under `Rainbow/` unchanged, the original MIT copyright notice, toolchain and Lake pins, `verify.py` and `Replay.lean`. The audit inventory and top-level imports have been extended. The library includes earlier contributions from the cycle, windmill and degeneracy-two projects. See that version’s [notice](https://github.com/QingCaiA/rainbow-book-quotas/blob/63770dba3aa99f14d206d3d3ae99503dfb4b5ed1/NOTICE.md). Its research note is linked as background.

[QingCaiA, rainbow-degeneracy-two, a07deded2c46a91e369bf4df8b7b286421236b9c](https://github.com/QingCaiA/rainbow-degeneracy-two/tree/a07deded2c46a91e369bf4df8b7b286421236b9c) supplies `LinearLower.lean` unchanged and the definitions `Split` and `DegeneracyTwo` from `Nine.lean` and `Four.lean`. That snapshot has no separate top-level licence file. It is the same publisher's code released here under the owner's MIT instructions, without changing the earlier snapshot. The general linear lower order is due to Wu and Yan.

The new modules adapt existing proof patterns for two-label allocation, graph presentations, layer counting, tree extension and least thresholds. The [claim map](CLAIMS.md) identifies the additions. No other source trees, compiled dependencies or third-party research texts are bundled.

## Software

Lean 4.19.0 is external. The [manifest](lake-manifest.json) pins nine packages. Their licences remain in the upstream checkouts. Mathlib, batteries, aesop, Qq, plausible, importGraph, proofwidgets and LeanSearchClient use Apache-2.0, and Cli uses MIT. See e.g. the [pinned mathlib licence](https://github.com/leanprover-community/mathlib4/blob/c44e0c8ee63ca166450922a373c7409c5d26b00b/LICENSE).
