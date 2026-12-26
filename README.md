# Conductor cutoffs, additive frequencies and GCD matrices

[Zenodo v1](https://doi.org/10.5281/zenodo.25615320) · [Hexagon](https://hexagonmath.org/2612.07397v1) · [Published TeX sources](https://github.com/Vulkin-prog/liouville-chowla-c0/blob/2e8f72add54e0550f5acc2579957d4a06749bdf9/publications/sources/cutoffs-sources.zip)

PDF SHA-256 · `dacf76bbde1c34fd05ecc0fcae5f9cdd42350dabe36e2363fa5938926a4b24e5`

## Lean formalization in progress

The targets include the transition between the two cutoffs, the variational principle and the bounds on GCD matrices.

Theorems 9.1 and 9.2 and Lemma 9.3 are proved. The conductor estimates, including Proposition 9.4, remain open. No Palomar submission has been made for this work.

[Proof map](docs/proof-map.md) · [Changes and limitations](docs/changes.md) · [Credits and licensing](NOTICE)

## Build

Lean 4.37.1 and Mathlib v4.37.1 are pinned. Run the following in a fresh checkout.

```sh
lake exe cache get
lake build
```

The paper is by Brice Pouly. The Lean proofs were prepared with substantial assistance from OpenAI Codex (GPT-6).

The pinned dependency [PrimeVariance](https://github.com/Vulkin-prog/prime-variance-lean/tree/ee507c1dca1c2d8ad825ade691d9069d1abea1ce) supplies a bound for the divisor count in positive powers of the argument. Its proof is independent of the zero results in that repository.
