# Conductor cutoffs, additive frequencies and GCD matrices

[Zenodo v1](https://doi.org/10.5281/zenodo.25615320) · [Hexagon](https://hexagonmath.org/2612.07397v1) · [Published TeX sources](https://github.com/Vulkin-prog/liouville-chowla-c0/blob/2e8f72add54e0550f5acc2579957d4a06749bdf9/publications/sources/cutoffs-sources.zip)

PDF SHA-256 · `dacf76bbde1c34fd05ecc0fcae5f9cdd42350dabe36e2363fa5938926a4b24e5`

## Lean 4.37.1

All 19 numbered statements have Lean proofs. The [article map](docs/proof-map.md)
links each part of the argument to the library. The [comparison table](docs/statements.md)
links 45 statements to the independent specification and their proofs. Six
supporting lemmas in §§5–8 are proved in the library without separate targets.
The [changes](docs/changes.md) describe simplifications, extensions and limits.

### Main results

For a bilinear sum over $mn\equiv c_q\bmod q$, compare removing small
character conductors and removing small additive denominators after
division by $n$. Write $T_q$ for the difference and $M,N$ for the
two lengths. The general upper and lower bounds allow different
cutoffs $F,D$. The first coefficient, the residue and a monotone
restriction on the summation region may depend on $q$.

Take $M=V$, $N=V^2$, $F=D=V$. Put $y=\log V$, $S=\sqrt{y/\log y}$ and
$H=\sqrt{y\log y}$. Normalize the difference by $Z_q=Q |T_q|/V^{5/2}$.
For fixed $t\ge 0$, let $p=2/(1+t/H)$. Over $V^{1+\delta}\le Q\le V^3$
with fixed $\delta>0$, the logarithm of the maximal squared mean

$$\left(Q^{-1}\sum_{Q<q\le 2Q}Z_q^p\right)^{2/p}$$

equals $(\Phi(t)+o(1))S$, where $\Phi(0)=2$. The same exponent holds for
two common sign sequences with small Fourier transforms and a fixed
nonzero class $a$ on moduli coprime to $a$. Restriction of the first
support to the primes is permitted. The signs there are still chosen.

The extremal second moment and the norm of the matrix
$((d,e)/\sqrt{de})_{V/2<d,e\le V}$ have a common variational description.
The proof gives exponential concentration for the two sampling laws in §2.
For an index set in a dyadic interval with at most $D_0$ representations
of every nontrivial ratio, the norm is $O(\sqrt{D_0})$. The bound for
values of $n^k+1$ on a dyad of values is uniform in $k\ge2$.

### Reproduce the checks

Use a fresh checkout. The default target builds [CutoffsSolution.lean](CutoffsSolution.lean)
and the [proof library](ConductorCutoffs.lean). Only the separate
[CutoffsChallenge.lean](CutoffsChallenge.lean) uses placeholders for the 45
statements to be compared. Its imports are all from Mathlib.

```sh
lake exe cache get
lake build
bash scripts/check.sh
```

The script checks the statement texts and the two compiled presentations
of the declarations. It prints each theorem's axioms and follows the
full graph of dependencies. The 45 roots reach 78,963 declarations in
2,701 modules. The only axioms are `propext`, `Classical.choice` and `Quot.sound`.
The [manual workflow](.github/workflows/palomar.yml) runs Palomar's
mechanical check on the selected commit. It has read access and
cannot submit or register the project.

### Sources and credits

[Provenance](formalization.yaml) · [Credits and licensing](NOTICE) · [Apache 2.0](LICENSE)

The paper is by Brice Pouly. The Lean proofs were prepared with substantial assistance from OpenAI Codex (GPT-6).

The pinned dependency [PrimeVariance](https://github.com/Vulkin-prog/prime-variance-lean/tree/ee507c1dca1c2d8ad825ade691d9069d1abea1ce) supplies an elementary divisor bound, additive orthogonality and identities for Dirichlet characters. These arguments are independent of the zero results in that repository.

The pinned dependency [KloostermanNumerators](https://github.com/Vulkin-prog/kloosterman-numerators-lean/tree/10eb0438cc093ea16e70c6c03ead90046f72bcfa) supplies the character transforms, induction of characters, reconstruction and the interval tree for §3.
