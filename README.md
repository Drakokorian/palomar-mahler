# Three valuation laws for binary Mahler products

**Daniel Cahill** · [Preprint](https://hexagonmath.org/2612.12310v1) · [Statement](Challenge.lean) · [Proof](Solution.lean)

Three formulas give the exact divisibility orders of Hankel determinants from binary Mahler products. Two give orders at two, including a shifted determinant, and one gives the order at three.

## What the proof covers

The comparison covers Han’s Conjectures 2.1, 2.3 and 2.5 for positive determinant sizes with the polynomial congruences and parameter ranges in the statement. In 2.1 the parameter m is a power of two at least four. In 2.5 it is three or a power of two. The general prime criterion in the paper lies outside these claims.

- `Dyadic.conjecture21` — Conjecture 2.1 for the ordinary determinant
- `Han.conjecture23` — Conjecture 2.3 for the congruence class modulo nine
- `Dyadic.conjecture25` — Conjecture 2.5 for the shifted determinant

## Proof outline

Finite products give stabilized coefficients. Integral row and column scaling isolates powers of two, followed by a nonsingularity argument modulo two. For the order at three, normalization and an outer anti-diagonal elimination give the required nonvanishing.

## Sources and earlier work

- [Nonvanishing of the Hankel determinants of Mahler products](https://arxiv.org/abs/2612.42464v1). Han gives the normalization, particular instances for m = 4 and shifted cases at small distances.
- [Expanded manuscript](https://github.com/GuoniuHan/mahlerhankel/blob/6029029c000933f10a6c16752549b6304736d0b7/mahlerhankel.pdf). See the concluding questions on pages 273–274.
- [Paperfolding and Catalan numbers](https://arxiv.org/abs/math/0406340). Earlier related lacunary determinants.
- [A curious class of Hankel determinants](https://arxiv.org/abs/1803.05164). Earlier related lacunary determinants.
- [Earlier Lean work](https://hexagonmath.org/src/2612.12310v1). The Lean 4.19.0 source was combined into one public module and ported to Lean 4.37.1. The port qualifies arithmetic and matrix lemmas and updates induction syntax, coefficient identities and simplifications.

## Reproduction

Lean 4.37.1 with Mathlib at 58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf. Use the pinned toolchain and committed Lake manifest. With Lean installed, run the following from the repository root on Linux with bubblewrap available.

```sh
lake build
lake comparator --config comparator.json
```

The theorem statements in `Challenge.lean` use deliberate proof placeholders. It imports no project code. The separate `Solution.lean` supplies complete proofs and prints their axiom dependencies. The permitted axioms are propositional extensionality, classical choice and quotient soundness.

Local builds and Comparator checks passed with the Lean and Nanoda kernels on macOS, where the Linux sandbox was unavailable. The [Comparator configuration](comparator.json) lists the claims being compared. Local checks do not constitute Palomar registration.

## Authorship and licence

The preprint credits OpenAI GPT-6.2 Astra and GPT-6.3 Astra for research, proof development, Lean formalization, verification and writing. OpenAI Codex (GPT-6) packaged the proof for Lean 4.37.1, prepared the standalone statement and ran local checks. Daniel Cahill directed the research. No independent human peer review or priority determination is claimed.

[MIT](LICENSE), copyright 2026 Daniel Cahill. Cited works and dependencies retain their own licences.
