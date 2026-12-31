# Disclosing consent can create regret without crossing the assigned school

[Zenodo archive](https://doi.org/10.5281/zenodo.25834346)

**Independent preprint · 2026-12-29** · [Yuanhongde Wang](https://orcid.org/0009-0002-0915-1481) · [Paper (PDF)](paper/main.pdf) · [LaTeX](paper/main.tex)

Counterexample to necessity in [Chen and Möller, Theoretical Economics 19(2), p. 647, n. 8](https://www.econstor.eu/bitstream/10419/320249/1/1895105897.pdf#page=14). In responsive EDA all four schools fill and the student has no justified envy, excluding Case 3.2.2.1. Without disclosure no deviation induces regret. For one feasible vector, the fixed report ABDC instead of ABCD is weakly safe for every compatible profile of strict orders and real scores, sometimes strictly better and sometimes tied. At the strict witness a single consent flip preserves the truthful matching and cutoffs but changes the gain to a loss. Paper proof with partial formalization; no classification, flexible-priorities result or priority claim. Offline replay from a trusted root: preinstall Lean 4.36.0 and Python 3; use `LEAN_PATH=. sh verify.sh`. An empty or unset path can trigger Lake in the portable wrapper.

否定回答 [Chen 与 Möller，Theoretical Economics 19(2)，第647页注8](https://www.econstor.eu/bitstream/10419/320249/1/1895105897.pdf#page=14) 的必要性问题。响应式 EDA 中四校均满且该生无正当嫉妒，不属 Case 3.2.2.1。未披露时不存在导致后悔的改报。披露一个可行同意向量后，固定改报 ABDC 相对真报 ABCD 在全部相容严格序及实数分数上不差，有时严格获益，有时持平。在严格获益情景只改一位同意决定，真报匹配和分数线不变，获益转为损失。纸面全证、部分形式化；不作完整分类、灵活优先权或首创主张。 离线复核须预装 Lean 4.36.0 和 Python 3，在可信根目录运行 `LEAN_PATH=. sh verify.sh`。便携入口在路径未设或为空时可能调用 Lake 取包。

## Verification

Only Lean 4.36.0 (Std, -j1) is recorded: 24 axiom reports. Offline, use a trusted project root, preinstalled Lean 4.36.0 with Std and Python 3, and run `LEAN_PATH=. sh verify.sh`. The source script requires this setting and the standard Elan layout. Do not leave LEAN_PATH unset or empty: a generated portable wrapper may enter lake env and resolve or fetch the Mathlib Git dependency when a manifest and dependency tree are absent. That fallback is not tested. The script checks Lean and regression only. Build the PDF separately with a primed cache: `tectonic --only-cached --untrusted paper/main.tex`. Kernel checks cover histories, the one-bit reversal, the raised-score tie, the report partition, all nine exact adverse awards, and conditional proposal, first-trade, trajectory and disclosure lemmas. DA/TP foundations, lower-contour arguments, realization and the local hypotheses for arbitrary compatible real-score markets remain on paper. The standard-library regression compares dated EDA to serial DA plus TP on 4160 fixed-profile inputs and checks 24 histories in Example L.

[Lean source](Key.lean) · [Reproduction log](VERIFICATION.txt). The manuscript is not an end-to-end Lean proof. This AI-assisted preprint has not been peer reviewed. The venues cited below are sources of the questions, not publication venues for this work. No priority claim is made.

## Problem sources and related work

- [Chen and Möller · Theoretical Economics 19 (2024), 635–666 · §6 p.647 n.8](https://doi.org/10.3982/TE4979)
- [Chen and Möller · journal text, §6, note 8 and Appendix C](https://onlinelibrary.wiley.com/doi/full/10.3982/TE4979)
- [Definition 1, p. 642 · inference and regret](https://www.econstor.eu/bitstream/10419/320249/1/1895105897.pdf#page=9)
- [Appendix C, Lemma 5, Case 3.2.2.1 · pp. 657–658](https://www.econstor.eu/bitstream/10419/320249/1/1895105897.pdf#page=24)
- [Appendix B, Lemma 2 · p. 650](https://www.econstor.eu/bitstream/10419/320249/1/1895105897.pdf#page=17)
- [Appendix C, Lemma 9 · pp. 660–662](https://www.econstor.eu/bitstream/10419/320249/1/1895105897.pdf#page=27)
- [Dur, Gitmez and Yılmaz · School choice under partial fairness · TP and permanence](https://doi.org/10.3982/TE2482)
- [Kesten · School choice with consent](https://doi.org/10.1162/qjec.2010.125.3.1297)
- [Belykh · Non-Obvious Manipulability and Regret-Free Truth-Telling for the School Choice Problem](https://doi.org/10.2139/ssrn.5196063)
- [Chen and Möller · working paper revised 2023](https://doi.org/10.2139/ssrn.3896306)
- [Afacan, Dur, Gitmez and Yılmaz · Improving the deferred acceptance with minimal compromise](https://doi.org/10.1016/j.geb.2025.12.001)

## Reproduce

Use the pinned Lean toolchain via elan, Python 3.10+ for any finite tests, and Tectonic for the PDF.

```sh
lake update
lake exe cache get
sh verify.sh
tectonic --untrusted paper/main.tex
```

## Citation and rights

See [citation metadata](CITATION.cff) and the [license](LICENSE). Copyright © 2026 Yuanhongde Wang. All rights reserved.
