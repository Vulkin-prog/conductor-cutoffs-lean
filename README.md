# Conductor cutoffs, additive frequencies and GCD matrices

[Zenodo v1](https://doi.org/10.5281/zenodo.25615320) · [Hexagon](https://hexagonmath.org/2612.07397v1) · [Published TeX sources](https://github.com/Vulkin-prog/liouville-chowla-c0/blob/2e8f72add54e0550f5acc2579957d4a06749bdf9/publications/sources/cutoffs-sources.zip)

PDF SHA-256 · `dacf76bbde1c34fd05ecc0fcae5f9cdd42350dabe36e2363fa5938926a4b24e5`

## Lean formalization in progress

The targets include the transition between the two cutoffs, the variational principle and the bounds on GCD matrices.

Theorems 1.1, 9.1 and 9.2, Proposition 9.4 and Lemmas 2.2, 3.1, 3.2, 4.1, 5.1, 6.1, 7.1–7.3, 8.1 and 9.3 are proved. The applications of Proposition 9.4 extend to every integer power shifted by one, of degree at least two. The unique entropy maximizer, the deficit identity and the strict gap off the optimizer are checked for every real tilt. The continuous entropy at fixed mass also satisfies a sharp global quartic enclosure. The prime sum in §5 is proved for the full series and for moving endpoints. The three Euler estimates hold simultaneously, with the second cost uniform over bounded perturbations. The closed-set upper bound of Theorem 2.1 holds for both the GCD matrix and the projection moments. The tilted second moment and the general-length estimate in §5 are also proved. The pointwise weights of §6 work for piecewise continuous densities. The cell estimates include arbitrary singular mass. The selection conclusion needed for the open-set lower bounds holds at every strict entropy threshold, using logarithmic cell weights. Both halves of the matrix assertion of Theorem 2.1 are proved, including varying Möbius sign choices. The deterministic error in §7 retains the power saving from the selection step. The finite sign moment estimates and a conditional first-moment lower bound are checked. The truncation and the two Fourier estimates are proved uniformly in the frequency. The main coefficient error is uniform in each modulus and the conditional lower bound now applies to the actual discrepancy. The estimates for the mean and maximum of the squared main coefficients hold, including a polynomially precise estimate for the mean. The unrestricted complete mean in (m-cancel) is zero. The sign transfer gains a factor of the square root of the logarithm and permits prescribed intermediate supports. The projection lower bound and the remaining transition results are open. No Palomar submission has been made for this work.

[Proof map](docs/proof-map.md) · [Changes and limitations](docs/changes.md) · [Credits and licensing](NOTICE)

## Build

Lean 4.37.1 and Mathlib v4.37.1 are pinned. Run the following in a fresh checkout.

```sh
lake exe cache get
lake build
```

The paper is by Brice Pouly. The Lean proofs were prepared with substantial assistance from OpenAI Codex (GPT-6).

The pinned dependency [PrimeVariance](https://github.com/Vulkin-prog/prime-variance-lean/tree/ee507c1dca1c2d8ad825ade691d9069d1abea1ce) supplies an elementary divisor bound, additive orthogonality and identities for Dirichlet characters. These arguments are independent of the zero results in that repository.

The pinned dependency [KloostermanNumerators](https://github.com/Vulkin-prog/kloosterman-numerators-lean/tree/10eb0438cc093ea16e70c6c03ead90046f72bcfa) supplies the character transforms, induction of characters, reconstruction and the interval tree for §3.
