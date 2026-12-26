# Independent comparison of the principal statements

[Article and library map](proof-map.md) · [Proof changes](changes.md) · [Configuration](../comparator.json)

The Challenge specifies the mathematical objects from Mathlib. The Solution
instantiates the corresponding library theorems. Names in the comparison
start with `Cutoffs`. The original proof names start with `ConductorCutoffs`
and have the same suffix. Each row links to the two declarations.

Theorems 1.1, 1.2, 2.1, 9.1 and 9.2, Corollaries 1.3 and 8.2, Proposition
9.4 and Lemmas 2.2, 3.1, 3.2, 4.1 and 9.3 all have direct targets below.
The other six numbered statements, Lemmas 5.1, 6.1, 7.1–7.3 and 8.1, are
proved in the library. They are documented in the article map and are
outside the list of separate comparison targets.

| Statement | Result | Derivation |
| --- | --- | --- |
| [Cutoffs.comparison_first](../CutoffsChallenge.lean#L244) | Theorem 1.1, first bound. Arbitrary lengths and every order in [1,2). | [proof](../CutoffsSolution.lean#L75) |
| [Cutoffs.comparison_second](../CutoffsChallenge.lean#L249) | Theorem 1.1, second bound. The exponent is uniform for a fixed power gap. | [proof](../CutoffsSolution.lean#L81) |
| [Cutoffs.comparison_lower](../CutoffsChallenge.lean#L255) | Theorem 1.1, third bound. Matching lower scale once the smaller cutoff and lengths are large. | [proof](../CutoffsSolution.lean#L88) |
| [Cutoffs.Profiles.star_finite](../CutoffsChallenge.lean#L303) | The candidate measure is finite for a nonnegative density parameter and positive denominator. | [proof](../CutoffsSolution.lean#L137) |
| [Cutoffs.Profiles.dual](../CutoffsChallenge.lean#L329) | Lemma 2.2. Exact dual formula, including the value outside the budget. | [proof](../CutoffsSolution.lean#L164) |
| [Cutoffs.Profiles.deficit](../CutoffsChallenge.lean#L332) | Equation (deficit). The unused budget and the singular mass both enter the deficit. | [proof](../CutoffsSolution.lean#L168) |
| [Cutoffs.Profiles.unique_maximizer](../CutoffsChallenge.lean#L336) | At the optimizing slope, only the stated density attains the peak. | [proof](../CutoffsSolution.lean#L173) |
| [Cutoffs.Profiles.strict_gap](../CutoffsChallenge.lean#L340) | Every closed set missing that optimizer has a strict gap in the exponent. | [proof](../CutoffsSolution.lean#L178) |
| [Cutoffs.Profiles.price_at_slope](../CutoffsChallenge.lean#L345) | The logarithmic expression for the integral in the transition function when t is nonzero. | [proof](../CutoffsSolution.lean#L184) |
| [Cutoffs.Profiles.maximum_scaled](../CutoffsChallenge.lean#L349) | Maximum over all profiles for a positive total density and arbitrary real tilt. | [proof](../CutoffsSolution.lean#L189) |
| [Cutoffs.Profiles.symmetry](../CutoffsChallenge.lean#L362) | Corollary 8.2. The envelope is invariant under reflection about one half. | [proof](../CutoffsSolution.lean#L203) |
| [Cutoffs.Profiles.expansion](../CutoffsChallenge.lean#L364) | The expansion through degree four has a sixth order remainder at one half. | [proof](../CutoffsSolution.lean#L206) |
| [Cutoffs.Profiles.parametrization](../CutoffsChallenge.lean#L368) | The exact parametrization of the envelope on the whole open interval. | [proof](../CutoffsSolution.lean#L211) |
| [Cutoffs.Profiles.best_constants](../CutoffsChallenge.lean#L373) | The optimal global quartic constants are 81/20 below and 20 above. | [proof](../CutoffsSolution.lean#L217) |
| [Cutoffs.Primes.all_density](../CutoffsChallenge.lean#L387) | The prime number theorem for the ordinary primes in this normalization. | [proof](../CutoffsSolution.lean#L232) |
| [Cutoffs.Primes.progression_density](../CutoffsChallenge.lean#L389) | Prime number theorem for every reduced residue class, including 1 and 3 modulo 4. | [proof](../CutoffsSolution.lean#L235) |
| [Cutoffs.Gram.variational](../CutoffsChallenge.lean#L452) | Theorem 2.1, matrix version. Open and closed bounds even with changing Möbius sign. | [proof](../CutoffsSolution.lean#L299) |
| [Cutoffs.Gram.global](../CutoffsChallenge.lean#L456) | The unrestricted profile set gives twice the square root of the total prime density. | [proof](../CutoffsSolution.lean#L304) |
| [Cutoffs.full_lower](../CutoffsChallenge.lean#L469) | Theorem 1.1. The lower bound is realized by witnesses on full rectangles. | [proof](../CutoffsSolution.lean#L318) |
| [Cutoffs.Transition.variational](../CutoffsChallenge.lean#L566) | Theorem 2.1, projection version. The rate is entropy minus t times total mass. | [proof](../CutoffsSolution.lean#L416) |
| [Cutoffs.Transition.global](../CutoffsChallenge.lean#L570) | The full profile space gives the scaled transition function. | [proof](../CutoffsSolution.lean#L422) |
| [Cutoffs.Transition.fixed](../CutoffsChallenge.lean#L575) | Theorem 1.2, polynomial bounds below two with lower exponent −10 uniform in p. | [proof](../CutoffsSolution.lean#L429) |
| [Cutoffs.Transition.near_two](../CutoffsChallenge.lean#L582) | Theorem 1.2, sharp transition for all primes, including either sign class. | [proof](../CutoffsSolution.lean#L440) |
| [Cutoffs.Transition.local_mass](../CutoffsChallenge.lean#L587) | Corollary 8.2, equality of local exponents after narrowing the band of masses. | [proof](../CutoffsSolution.lean#L447) |
| [Cutoffs.Transition.extended_excess](../CutoffsChallenge.lean#L608) | Corollary 1.3. Exponential lower bound throughout the extended window. | [proof](../CutoffsSolution.lean#L470) |
| [Cutoffs.Transition.larger](../CutoffsChallenge.lean#L613) | Corollary 1.3. Any fixed logarithmic loss may fail even at the enlarged length. | [proof](../CutoffsSolution.lean#L477) |
| [Cutoffs.Concentration.law_moduli](../CutoffsChallenge.lean#L678) | Equation (distribution) at the sharp exponent for the second moment. | [proof](../CutoffsSolution.lean#L543) |
| [Cutoffs.Concentration.law_indices](../CutoffsChallenge.lean#L684) | The same distribution for the squared moduli of a top eigenvector. | [proof](../CutoffsSolution.lean#L551) |
| [Cutoffs.RatioBound.cross](../CutoffsChallenge.lean#L715) | Theorem 9.1. Mixed estimate for arbitrary two subsets. | [proof](../CutoffsSolution.lean#L584) |
| [Cutoffs.RatioBound.height_norm](../CutoffsChallenge.lean#L719) | Theorem 9.1. Height matrix bound with square-root dependence on D. | [proof](../CutoffsSolution.lean#L589) |
| [Cutoffs.RatioBound.gcd_norm](../CutoffsChallenge.lean#L724) | Theorem 9.1. GCD bound on any comparable list of distinct natural numbers from the set. | [proof](../CutoffsSolution.lean#L595) |
| [Cutoffs.ratio_pairs](../CutoffsChallenge.lean#L753) | Lemma 9.3. Uniformly bounded multiplicity of every positive ratio except one. | [proof](../CutoffsSolution.lean#L625) |
| [Cutoffs.polynomial_norm](../CutoffsChallenge.lean#L757) | Theorem 9.2. Both norm bounds, also on subsets after division by any common divisor. | [proof](../CutoffsSolution.lean#L630) |
| [Cutoffs.Restricted.Tsum_univ](../CutoffsChallenge.lean#L794) | Retaining every conductor recovers the discrepancy exactly. | [proof](../CutoffsSolution.lean#L668) |
| [Cutoffs.Restricted.polynomial_blocks](../CutoffsChallenge.lean#L813) | Proposition 9.4. Restricted moment under a logarithmic divisor norm assumption. | [proof](../CutoffsSolution.lean#L688) |
| [Cutoffs.Restricted.bounded_blocks](../CutoffsChallenge.lean#L820) | Proposition 9.4 for coefficients bounded by one on the second interval. | [proof](../CutoffsSolution.lean#L696) |
| [Cutoffs.ShiftedPowers.bounded_arguments](../CutoffsChallenge.lean#L835) | Multiplicity at most one for nontrivial ratios on a dyad of arguments. | [proof](../CutoffsSolution.lean#L712) |
| [Cutoffs.ShiftedPowers.bounded_values](../CutoffsChallenge.lean#L838) | Multiplicity at most one on a dyad of values, independently of k at least two. | [proof](../CutoffsSolution.lean#L716) |
| [Cutoffs.ShiftedPowers.values_norm](../CutoffsChallenge.lean#L841) | Uniform norm bound on every subset of such a dyad of values. | [proof](../CutoffsSolution.lean#L720) |
| [Cutoffs.ShiftedPowers.power_blocks](../CutoffsChallenge.lean#L845) | The restricted estimate when the moduli or the retained conductors are shifted powers. | [proof](../CutoffsSolution.lean#L725) |
| [Cutoffs.kernel_law](../CutoffsChallenge.lean#L891) | Lemma 3.1. Exact character multiplier on unit products. | [proof](../CutoffsSolution.lean#L772) |
| [Cutoffs.little_divisor_strong](../CutoffsChallenge.lean#L901) | Divisor concentration estimate with constant 2 to the power k minus one. | [proof](../CutoffsSolution.lean#L783) |
| [Cutoffs.Grids.grid_cover](../CutoffsChallenge.lean#L923) | Lemma 4.1. Uniform grid bound with no logarithmic loss. | [proof](../CutoffsSolution.lean#L806) |
| [Cutoffs.Sieve.induction_one](../CutoffsChallenge.lean#L981) | Lemma 3.2 for the constant conductor weight. | [proof](../CutoffsSolution.lean#L865) |
| [Cutoffs.Sieve.induction_tau](../CutoffsChallenge.lean#L986) | Lemma 3.2 for the divisor weight in the power range. | [proof](../CutoffsSolution.lean#L872) |
