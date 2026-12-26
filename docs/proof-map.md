# Proof map for cutoffs

The table follows the section order and source labels of [the published article](https://doi.org/10.5281/zenodo.25615320).
The [comparison table](statements.md) lists the separate principal claims and links to their proofs.

| Section | Subject | Article labels | Status |
| --- | --- | --- | --- |
| 1 | Two cutoffs in a bilinear sum | `th:comparison`, `th:transition`, `cor:larger` | 1.1–1.3 proved |
| 2 | The distribution of the prime factors | `th:variational`, `lem:dual` | 2.1 and 2.2 proved |
| 3 | Conductor and denominator blocks | `lem:law`, `lem:induction` | 3.1 and 3.2 proved |
| 4 | A cover by common grids | `lem:grids` | Proved with a stronger bound |
| 5 | Upper bounds with prescribed prime factors | `lem:Euler` | 5.1 proved |
| 6 | Selecting indices for the lower bounds | `lem:select` | 6.1 proved with the original weights and a second construction |
| 7 | Realizing the weights in a fixed class | `lem:pointwise`, `lem:fourier`, `lem:main-coeff` | 7.1–7.3 and the mean and maximum estimates proved |
| 8 | From the random coefficients to signs | `lem:transfer`, `cor:profile` | 8.1 and 8.2 proved |
| 9 | Bounded ratio multiplicities | `th:ratios`, `th:poly`, `lem:ratio`, `pr:poly-block` | 9.1–9.4 proved |
| 10 | Examples for arbitrary lengths | Supporting argument | Proved, including the three examples |

## Verified components

- [Multiplicity](../ConductorCutoffs/Multiplicity.lean) defines `RatioBound`, including positivity, the lower bound on $D$ and the multiplicity of every ordered nontrivial ratio.
- [Incidence](../ConductorCutoffs/Incidence.lean) and [OneCenter](../ConductorCutoffs/OneCenter.lean) give the one-center bound. [PairCover](../ConductorCutoffs/PairCover.lean) and [Neighbors](../ConductorCutoffs/Neighbors.lean) handle two centers.
- [FourthMoment](../ConductorCutoffs/FourthMoment.lean) proves (box-fourth) on arbitrary finite ranges using the series proved in [DivisorSeries](../ConductorCutoffs/DivisorSeries.lean).
- [Threshold](../ConductorCutoffs/Threshold.lean) proves the eighth-power bound on the height counts. [CrossRatios](../ConductorCutoffs/CrossRatios.lean) gives (cross-ratios) as `RatioBound.cross`.
- [Operator](../ConductorCutoffs/Operator.lean) lifts rectangle bounds to the Euclidean operator norm. [Ratios](../ConductorCutoffs/Ratios.lean) finishes Theorem 9.1 with `RatioBound.height_norm` and `RatioBound.gcd_norm`.

- [ShiftedPower](../ConductorCutoffs/ShiftedPower.lean) and [Determinant](../ConductorCutoffs/Determinant.lean) bound the shifted determinant, and [AffineRoots](../ConductorCutoffs/AffineRoots.lean) excludes a polynomial identity on a line.
- [Lattice](../ConductorCutoffs/Lattice.lean) counts solutions on the lines. [PolynomialScale](../ConductorCutoffs/PolynomialScale.lean) proves Lemma 9.3 as `ratio_pairs` for integer polynomials and all positive real ratios other than one.

- [HarmonicMoments](../ConductorCutoffs/HarmonicMoments.lean) estimates weighted harmonic sums. [DivisorMatrix](../ConductorCutoffs/DivisorMatrix.lean) proves `RatioBound.divisor_norm` by summing over the full square of numerator-denominator pairs.
- [PolynomialValues](../ConductorCutoffs/PolynomialValues.lean) and [DividedValues](../ConductorCutoffs/DividedValues.lean) establish positivity, injectivity, comparison of sizes and the ratio bound on each divided subset. [PolynomialNorm](../ConductorCutoffs/PolynomialNorm.lean) proves both estimates (Ggeneral) in `polynomial_norm`. The examples after the theorem are separate.

- [BernoulliPrimes](../ConductorCutoffs/BernoulliPrimes.lean) and [DivisorProfile](../ConductorCutoffs/DivisorProfile.lean) give the probability on subsets of primes and its cumulative masses.
- [AdditiveBlocks](../ConductorCutoffs/AdditiveBlocks.lean) and [ConductorBlocks](../ConductorCutoffs/ConductorBlocks.lean) prove the two cumulative identities. [Law](../ConductorCutoffs/Law.lean) separates the exact denominators in `law_exact` and proves Lemma 3.1 in `kernel_law`.

- [SmallDivisors](../ConductorCutoffs/SmallDivisors.lean) proves both `little_divisor_strong` and the original `little_divisor`. [PrimitiveGrids](../ConductorCutoffs/PrimitiveGrids.lean) and [PrimitiveWeight](../ConductorCutoffs/PrimitiveWeight.lean) prove the two versions of (primitive).
- [SieveWeights](../ConductorCutoffs/SieveWeights.lean) defines the zero extension, $E,D_1,D_2$ and proves the squarefree identity. [WeightedLifts](../ConductorCutoffs/WeightedLifts.lean), [CofactorAverage](../ConductorCutoffs/CofactorAverage.lean) and [FixedSieve](../ConductorCutoffs/FixedSieve.lean) establish (induction) on a common interval.
- [MovingSieve](../ConductorCutoffs/MovingSieve.lean) treats moving disjoint intervals. [InductionSieve](../ConductorCutoffs/InductionSieve.lean) finishes Lemma 3.2 in `Sieve.induction_one` and `Sieve.induction_tau`.

- [PrimaryRemoval](../ConductorCutoffs/PrimaryRemoval.lean), [DivisorDescent](../ConductorCutoffs/DivisorDescent.lean) and [Cover](../ConductorCutoffs/Cover.lean) prove the mean value inequality and the abstract grid bound `Grids.cover_bound`.
- [CommonGrid](../ConductorCutoffs/CommonGrid.lean) and [GridCover](../ConductorCutoffs/GridCover.lean) prove (grid), (parseval) and a strengthening of Lemma 4.1 in `Grids.grid_cover`. The original choice of exponent appears in `Grids.lemma_grids`.

- [Projection](../ConductorCutoffs/Projection.lean), [DyadicBlocks](../ConductorCutoffs/DyadicBlocks.lean) and [BlockForm](../ConductorCutoffs/BlockForm.lean) establish the equality of kernels and the exact reconstruction by dyads, including the vanishing criterion (dyads).
- [BlockCauchy](../ConductorCutoffs/BlockCauchy.lean), [ProjectionEnergy](../ConductorCutoffs/ProjectionEnergy.lean) and [BlockEstimate](../ConductorCutoffs/BlockEstimate.lean) give (block) as `Proj.estimate`. [TauWeights](../ConductorCutoffs/TauWeights.lean), [BlockPrice](../ConductorCutoffs/BlockPrice.lean) and [BlockChoices](../ConductorCutoffs/BlockChoices.lean) establish the three choices of weights for §4.

- [LengthRegime](../ConductorCutoffs/LengthRegime.lean) and [ComparisonRates](../ConductorCutoffs/ComparisonRates.lean) control the two length regimes. [BlockMean](../ConductorCutoffs/BlockMean.lean), [SecondMean](../ConductorCutoffs/SecondMean.lean) and [LayerMean](../ConductorCutoffs/LayerMean.lean) sum over moduli and dyadic blocks.
- [RegionLayers](../ConductorCutoffs/RegionLayers.lean) and [RegionMean](../ConductorCutoffs/RegionMean.lean) reconstruct monotone regions. [MomentTransfer](../ConductorCutoffs/MomentTransfer.lean) interpolates. [ComparisonUpper](../ConductorCutoffs/ComparisonUpper.lean) proves (first) and (second) in `comparison_first` and `comparison_second`.

- [DivisorMass](../ConductorCutoffs/DivisorMass.lean) and [MassAverage](../ConductorCutoffs/MassAverage.lean) control unit density, primitive character counts and the first moment of the divisor sum. [OddSupply](../ConductorCutoffs/OddSupply.lean) counts odd choices in real intervals.
- [UnitSupply](../ConductorCutoffs/UnitSupply.lean) gives `unit_error`. [UniformConstants](../ConductorCutoffs/UniformConstants.lean) fixes the common constants and thresholds. [LawMass](../ConductorCutoffs/LawMass.lean) bounds the multiplier on the two relevant events.
- [Representations](../ConductorCutoffs/Representations.lean) proves `small_choice`, `rep_gain` and `reps_count`. [SharedIndex](../ConductorCutoffs/SharedIndex.lean) selects one common index in `shared_index`.

- [ClassFourier](../ConductorCutoffs/ClassFourier.lean) extracts a character coefficient and computes the energy over reduced classes. [ExamplesForm](../ConductorCutoffs/ExamplesForm.lean) assembles local choices. [SmallCharacter](../ConductorCutoffs/SmallCharacter.lean) and [SmallExample](../ConductorCutoffs/SmallExample.lean) prove the first lower bound.
- [ConductorGain](../ConductorCutoffs/ConductorGain.lean), [MaximalRow](../ConductorCutoffs/MaximalRow.lean) and [ManyConductors](../ConductorCutoffs/ManyConductors.lean) give the second example. [PairedDenominators](../ConductorCutoffs/PairedDenominators.lean), [NonunitSpike](../ConductorCutoffs/NonunitSpike.lean), [Spikes](../ConductorCutoffs/Spikes.lean) and [SpikedRow](../ConductorCutoffs/SpikedRow.lean) give the third.
- [ComparisonLower](../ConductorCutoffs/ComparisonLower.lean) proves (three) as `comparison_witness` for full rectangles and `comparison_lower` over the full class, completing Theorem 1.1.

- [RatioEnergy](../ConductorCutoffs/RatioEnergy.lean), [GramCriterion](../ConductorCutoffs/GramCriterion.lean), [CofactorPair](../ConductorCutoffs/CofactorPair.lean) and [IncidenceNorm](../ConductorCutoffs/IncidenceNorm.lean) bound the incidence operator from either Gram matrix.
- [PrimitiveSelection](../ConductorCutoffs/PrimitiveSelection.lean) and [PacketMajorant](../ConductorCutoffs/PacketMajorant.lean) construct the common majorant. [RestrictedAtoms](../ConductorCutoffs/RestrictedAtoms.lean), [AtomEstimate](../ConductorCutoffs/AtomEstimate.lean) and [IncidenceTransfer](../ConductorCutoffs/IncidenceTransfer.lean) bound each restricted block.
- [RestrictedLayer](../ConductorCutoffs/RestrictedLayer.lean) proves `Restricted.Tsum_univ`. [RestrictedMean](../ConductorCutoffs/RestrictedMean.lean) and [RestrictedRegions](../ConductorCutoffs/RestrictedRegions.lean) assemble the bounds. [PolynomialBlocks](../ConductorCutoffs/PolynomialBlocks.lean) proves Proposition 9.4 in `Restricted.polynomial_blocks` and its bounded coefficient version in `Restricted.bounded_blocks`.

- [PowerProducts](../ConductorCutoffs/PowerProducts.lean) and [PowerRatios](../ConductorCutoffs/PowerRatios.lean) prove uniqueness for $n^k+1$ on argument and value dyads. [PowerBlocks](../ConductorCutoffs/PowerBlocks.lean) proves `ShiftedPowers.power_blocks` and `ShiftedPowers.values_norm` uniformly for $k\ge 2$.

- [AffinityApprox](../ConductorCutoffs/AffinityApprox.lean) proves the approximation on a proper metric space. [ProfileDensity](../ConductorCutoffs/ProfileDensity.lean) uses the Radon–Nikodym derivative, and [ProfileTrial](../ConductorCutoffs/ProfileTrial.lean) treats profiles with a finite first moment.
- [ProfileMoment](../ConductorCutoffs/ProfileMoment.lean) and [ProfileCompact](../ConductorCutoffs/ProfileCompact.lean) give `Profiles.inBudget_iff` and `Profiles.compact_budget`. [ProfileOutside](../ConductorCutoffs/ProfileOutside.lean) treats all other profiles. [ProfileDual](../ConductorCutoffs/ProfileDual.lean) proves Lemma 2.2 as `Profiles.dual` and `Profiles.entropy_usc`.

- [StarMeasure](../ConductorCutoffs/StarMeasure.lean) gives `Profiles.star_total`. [ProfileMaximum](../ConductorCutoffs/ProfileMaximum.lean) proves `Profiles.deficit` and `Profiles.unique_maximizer`, including equality cases with singular parts. [ProfileGap](../ConductorCutoffs/ProfileGap.lean) proves `Profiles.strict_gap` and the finite covering statement.
- [ProfileSlope](../ConductorCutoffs/ProfileSlope.lean) computes `I_t`, and [ProfileScale](../ConductorCutoffs/ProfileScale.lean) gives `Profiles.maximum_scaled` for every real `t`.

- [ProfileOne](../ConductorCutoffs/ProfileOne.lean), [ProfileMonotone](../ConductorCutoffs/ProfileMonotone.lean) and [ProfileRange](../ConductorCutoffs/ProfileRange.lean) prove the parametrization, strict monotonicity and range of `Profiles.h`.
- [ProfileLog](../ConductorCutoffs/ProfileLog.lean), [ProfilePath](../ConductorCutoffs/ProfilePath.lean) and [ProfileQuartic](../ConductorCutoffs/ProfileQuartic.lean) yield the bounds. [ProfileEnvelope](../ConductorCutoffs/ProfileEnvelope.lean) proves `Profiles.symmetry`, `Profiles.quartic` and `Profiles.expansion`. [ProfileSharp](../ConductorCutoffs/ProfileSharp.lean) proves `Profiles.best_constants`.
- [ProfileLimits](../ConductorCutoffs/ProfileLimits.lean) proves `Profiles.Bounds.local_mass`, `Profiles.Bounds.global` and `Profiles.Bounds.gap` under the open and closed bounds.

- [PrimeClasses](../ConductorCutoffs/PrimeClasses.lean) sets out the density hypothesis and `Primes.all_density`. [PrimeUniform](../ConductorCutoffs/PrimeUniform.lean) proves uniform estimates on logarithmic windows.
- [PrimeContinuous](../ConductorCutoffs/PrimeContinuous.lean), [PrimeTail](../ConductorCutoffs/PrimeTail.lean) and [PrimeMoving](../ConductorCutoffs/PrimeMoving.lean) justify the continuous test functions and the tail. [PrimePrice](../ConductorCutoffs/PrimePrice.lean) gives `Primes.cost_convergence` and [PrimeIntegral](../ConductorCutoffs/PrimeIntegral.lean) gives `Primes.prime_integral`.

- [EulerPowers](../ConductorCutoffs/EulerPowers.lean) and [EulerSecond](../ConductorCutoffs/EulerSecond.lean) prove the prime-power reduction and the uniform second-cost estimate of Lemma 5.1. [PrimeHarmonic](../ConductorCutoffs/PrimeHarmonic.lean) and [EulerFactors](../ConductorCutoffs/EulerFactors.lean) supply the two small errors.

- [Empirical](../ConductorCutoffs/Empirical.lean) proves the mass and first-moment formulas and the two budgets. [EulerPerturbation](../ConductorCutoffs/EulerPerturbation.lean) proves multiplicativity of the exponential. [EulerPrice](../ConductorCutoffs/EulerPrice.lean) and [EulerConditions](../ConductorCutoffs/EulerConditions.lean) check the local hypotheses.
- [EulerJ](../ConductorCutoffs/EulerJ.lean) proves (firstEuler). [EulerLinear](../ConductorCutoffs/EulerLinear.lean) and [EulerFirst](../ConductorCutoffs/EulerFirst.lean) control the linear terms including the tails. [EulerLemma](../ConductorCutoffs/EulerLemma.lean) gives Lemma 5.1 as `Euler.euler` and the matrix cost as `Euler.matrix_cost`.

- [GramForm](../ConductorCutoffs/GramForm.lean), [GramPartition](../ConductorCutoffs/GramPartition.lean) and [GramNorm](../ConductorCutoffs/GramNorm.lean) handle positivity, partitions and the operator norm. [GramWeighted](../ConductorCutoffs/GramWeighted.lean) and [GramLocal](../ConductorCutoffs/GramLocal.lean) give (matrix-upper) and (localbound). [GramUpper](../ConductorCutoffs/GramUpper.lean) proves (upper-set) for the matrix, with arbitrary further restrictions. [LogRate](../ConductorCutoffs/LogRate.lean) implements the empty-set convention.

- [TiltedGrid](../ConductorCutoffs/TiltedGrid.lean) and [TiltedBand](../ConductorCutoffs/TiltedBand.lean) transfer the exponential tilt to the complementary factor. [TiltedMean](../ConductorCutoffs/TiltedMean.lean) sums the layers. [TiltedPrices](../ConductorCutoffs/TiltedPrices.lean) handles the doubled cutoff. [TiltedBoundary](../ConductorCutoffs/TiltedBoundary.lean) proves (mgf) and (uniform).

- [ScarcityCost](../ConductorCutoffs/ScarcityCost.lean) and [ScarcityMean](../ConductorCutoffs/ScarcityMean.lean) give the exponential moment and (scarcity). [TransitionHolder](../ConductorCutoffs/TransitionHolder.lean) and [TransitionCover](../ConductorCutoffs/TransitionCover.lean) implement the interpolation. [TransitionUpper](../ConductorCutoffs/TransitionUpper.lean) proves (upper-set) for projections. [TransitionConsequences](../ConductorCutoffs/TransitionConsequences.lean) gives the upper half of (near-two).

- [ResonatorFactors](../ConductorCutoffs/ResonatorFactors.lean), [ResonatorFour](../ConductorCutoffs/ResonatorFour.lean) and [ResonatorProduct](../ConductorCutoffs/ResonatorProduct.lean) prove the exact identities. [ResonatorBounds](../ConductorCutoffs/ResonatorBounds.lean), [ResonatorTest](../ConductorCutoffs/ResonatorTest.lean) and [ResonatorSelect](../ConductorCutoffs/ResonatorSelect.lean) estimate the effect of exponential tilts. [ResonatorRemote](../ConductorCutoffs/ResonatorRemote.lean), [ResonatorBand](../ConductorCutoffs/ResonatorBand.lean) and [ResonatorPeak](../ConductorCutoffs/ResonatorPeak.lean) give the remaining finite bounds.

- [ResonatorCosts](../ConductorCutoffs/ResonatorCosts.lean), [ResonatorClean](../ConductorCutoffs/ResonatorClean.lean), [ResonatorChoice](../ConductorCutoffs/ResonatorChoice.lean) and [ResonatorSelection](../ConductorCutoffs/ResonatorSelection.lean) give the simultaneous estimates `Resonator.select` for prescribed aggregate inputs.

- [ProfileProbes](../ConductorCutoffs/ProfileProbes.lean) and [EmpiricalProbes](../ConductorCutoffs/EmpiricalProbes.lean) give finite normalized coordinates and stability under extra factors.
- [ProfileMesh](../ConductorCutoffs/ProfileMesh.lean), [ProfileCellCost](../ConductorCutoffs/ProfileCellCost.lean), [ProfileMeshBounds](../ConductorCutoffs/ProfileMeshBounds.lean) and [ProfileMeshTests](../ConductorCutoffs/ProfileMeshTests.lean) control cell masses, first moments, affinity and weak coordinates.

- [TilePool](../ConductorCutoffs/TilePool.lean) and [TileLimits](../ConductorCutoffs/TileLimits.lean) implement the logarithmic cell weights and their limiting gain.
- [TileTests](../ConductorCutoffs/TileTests.lean), [TileBounds](../ConductorCutoffs/TileBounds.lean) and [TileProbes](../ConductorCutoffs/TileProbes.lean) bound the support and all weak coordinates on that support.
- [TileScheme](../ConductorCutoffs/TileScheme.lean) and [ProfileSelection](../ConductorCutoffs/ProfileSelection.lean) prove `Cells.selection` for every allowed target, open neighborhood and strict entropy threshold.

- [RegularProfiles](../ConductorCutoffs/RegularProfiles.lean), [RegularIntegrals](../ConductorCutoffs/RegularIntegrals.lean) and [RegularSampling](../ConductorCutoffs/RegularSampling.lean) evaluate the limiting gain and means for `Cells.recipe`.
- [RegularInput](../ConductorCutoffs/RegularInput.lean), [RegularTests](../ConductorCutoffs/RegularTests.lean), [RegularControl](../ConductorCutoffs/RegularControl.lean) and [RegularSupport](../ConductorCutoffs/RegularSupport.lean) handle all input conditions. [RegularSelection](../ConductorCutoffs/RegularSelection.lean) proves Lemma 6.1 as `Cells.Regular.select`.

- [PrimeSupply](../ConductorCutoffs/PrimeSupply.lean), [PrimeRestrictions](../ConductorCutoffs/PrimeRestrictions.lean), [PrimeReservoir](../ConductorCutoffs/PrimeReservoir.lean) and [PrimeExtension](../ConductorCutoffs/PrimeExtension.lean) supply the extra primes, sign and mass estimates.
- [GramDilation](../ConductorCutoffs/GramDilation.lean), [GramExtension](../ConductorCutoffs/GramExtension.lean) and [GramLower](../ConductorCutoffs/GramLower.lean) prove `Gram.variational`, `Gram.global` and `Gram.local_mass`. The latter is the matrix analogue of the local exponent in §8.

- [PrimitiveResponse](../ConductorCutoffs/PrimitiveResponse.lean), [Cycles](../ConductorCutoffs/Cycles.lean) and [PrimeResponse](../ConductorCutoffs/PrimeResponse.lean) give the real primitive kernel and its three local values.
- [PrimitiveAverages](../ConductorCutoffs/PrimitiveAverages.lean), [PrimitivePair](../ConductorCutoffs/PrimitivePair.lean) and [PrimitiveOrthogonal](../ConductorCutoffs/PrimitiveOrthogonal.lean) prove (R-abs) and orthogonality, including the fixed multiplier.
- [CycleIntervals](../ConductorCutoffs/CycleIntervals.lean), [BoxAverage](../ConductorCutoffs/BoxAverage.lean), [PrimitiveWindow](../ConductorCutoffs/PrimitiveWindow.lean), [PrimitiveDebt](../ConductorCutoffs/PrimitiveDebt.lean) and [PrimitiveError](../ConductorCutoffs/PrimitiveError.lean) yield Lemma 7.1 as `Signs.pointwise` in [PrimitivePointwise](../ConductorCutoffs/PrimitivePointwise.lean).

- [SignLaw](../ConductorCutoffs/SignLaw.lean), [SignExpectation](../ConductorCutoffs/SignExpectation.lean) and [SignOrthogonal](../ConductorCutoffs/SignOrthogonal.lean) define the possibly biased product law and compute first and second moments.
- [SignPowers](../ConductorCutoffs/SignPowers.lean), [SignMoments](../ConductorCutoffs/SignMoments.lean), [SignComplex](../ConductorCutoffs/SignComplex.lean), [SignJensen](../ConductorCutoffs/SignJensen.lean) and [SignBilinear](../ConductorCutoffs/SignBilinear.lean) give high moments.
- [SignFourth](../ConductorCutoffs/SignFourth.lean) and [SignCondition](../ConductorCutoffs/SignCondition.lean) prove `Cube.conditional` and the coordinate extraction formula.

- [SignSystem](../ConductorCutoffs/SignSystem.lean) and [LastAverage](../ConductorCutoffs/LastAverage.lean) give the deterministic setup and collision bound. [SignRow](../ConductorCutoffs/SignRow.lean) controls the discarded energy.
- [RandomRows](../ConductorCutoffs/RandomRows.lean) and [SignPower](../ConductorCutoffs/SignPower.lean) compute the two finite sign averages. In [SignFourier](../ConductorCutoffs/SignFourier.lean), `Signs.fourier` and `Signs.Fourier.expectations` give Lemma 7.2.

- [ConductorInner](../ConductorCutoffs/ConductorInner.lean), [PrimitiveMean](../ConductorCutoffs/PrimitiveMean.lean), [ProgressionError](../ConductorCutoffs/ProgressionError.lean) and [PrimitiveRR](../ConductorCutoffs/PrimitiveRR.lean) prove (RR). [KernelNonunit](../ConductorCutoffs/KernelNonunit.lean) retains the nonunit contribution.
- [FirstPrimes](../ConductorCutoffs/FirstPrimes.lean) proves the size bounds for $M_q$. [SignDiscrepancy](../ConductorCutoffs/SignDiscrepancy.lean) identifies the conditional mean. [SignCoefficient](../ConductorCutoffs/SignCoefficient.lean) proves Lemma 7.3 as `Signs.main_coefficient` and starts §8 with `Signs.Accurate.conditional`.

- [PrimitiveMultiplier](../ConductorCutoffs/PrimitiveMultiplier.lean), [SignLoad](../ConductorCutoffs/SignLoad.lean) and [SignMaximum](../ConductorCutoffs/SignMaximum.lean) give the multiplier and the two maximum estimates. [SignAnchor](../ConductorCutoffs/SignAnchor.lean) and [SignExtension](../ConductorCutoffs/SignExtension.lean) construct the moduli with the required sign and profile.
- [SignCarriers](../ConductorCutoffs/SignCarriers.lean) counts completions of each pair. [SignCross](../ConductorCutoffs/SignCross.lean) proves (cross). [SignAverage](../ConductorCutoffs/SignAverage.lean) proves (Amean) in terms of the retained sum of Lemma 6.1 as `Signs.mean`.

- [PrimitiveCorrelation](../ConductorCutoffs/PrimitiveCorrelation.lean), [PrimitiveBlocks](../ConductorCutoffs/PrimitiveBlocks.lean) and [PrimitiveCancellation](../ConductorCutoffs/PrimitiveCancellation.lean) prove (m-cancel) and its zero complete mean via `Signs.m_cancel` and `Signs.cancellation`.

- [Transfer with prescribed support](../ConductorCutoffs/SignTransfer.lean) · `Signs.transfer` (8.1), with the supporting functional in [SignDuality](../ConductorCutoffs/SignDuality.lean), removal of the discarded rows in [SignRemoval](../ConductorCutoffs/SignRemoval.lean), the [frequency grid](../ConductorCutoffs/WaveGrid.lean) and [rounding](../ConductorCutoffs/SignRoundChoice.lean).

- [Projection principle](../ConductorCutoffs/TransitionLower.lean) · `Transition.variational` (2.1), `Transition.near_two` (1.2, varying order) and `Transition.local_mass` (8.2). See [domain specifications](../ConductorCutoffs/TransitionDomain.lean) and [the lower estimate at extended lengths](../ConductorCutoffs/SignLower.lean). The finite-set witnesses are in [SignWitness](../ConductorCutoffs/SignWitness.lean).

- [Fixed orders](../ConductorCutoffs/TransitionFixed.lean) · `Transition.fixed` and `Transition.fixed_lower` complete 1.2, using the [zero-profile construction](../ConductorCutoffs/SignPolynomial.lean) and [the exact scaling of the moment](../ConductorCutoffs/TransitionScale.lean).

- [Longer lengths](../ConductorCutoffs/TransitionFailure.lean) · `Transition.larger` (1.3) uses exactly the integer V, ceiling, square-root scale and original error moment. See also [the exponential excess](../ConductorCutoffs/TransitionLonger.lean), valid over the full interval of permitted lengths.

- [Concentration of moduli](../ConductorCutoffs/ModulusProbability.lean) · `Concentration.moduli`. [Complex matrix](../ConductorCutoffs/EigenvectorExistence.lean) · `Concentration.positive`, `Concentration.exists_top`. [Concentration of indices](../ConductorCutoffs/EigenvectorConcentration.lean) · `Concentration.indices` and the [finite restriction inequality](../ConductorCutoffs/EigenvectorBounds.lean).

- [Both formulas in (distribution)](../ConductorCutoffs/PrimeDistribution.lean) · `Concentration.law_moduli` and `Concentration.law_indices`. The [sampling statement](../ConductorCutoffs/CutProbability.lean), [arithmetic statistics](../ConductorCutoffs/CutReadout.lean) and [two integrals](../ConductorCutoffs/CutIntegrals.lean) separate the two limits and their common justification.

- [Explicit corollaries](../ConductorCutoffs/Corollaries.lean) · `full_lower` gives the full rectangle version of Theorem 1.1. `Profiles.parametrization` states the parameter range and the value of the entropy curve.

- [Prime progressions](../ConductorCutoffs/Progressions.lean) · `Primes.progression_density` and `Primes.progressions` instantiate §2 on reduced residue classes. [Modulo four](../ConductorCutoffs/ModuloFour.lean) · `Primes.share_four`, `Primes.matrix_four` and `Primes.moment_four` prove the example with both conventions for 2.

The 19 numbered statements are proved in the library. There are 45 independent comparison targets. The [comparison table](statements.md) distinguishes the two lists.
