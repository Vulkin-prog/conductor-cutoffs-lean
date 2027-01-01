# Changes from version 1

## §9 · Proof details

- The single-center estimate counts all admissible pairs of representatives on arbitrary sets of numerators and denominators. Primitive representations are unnecessary there. For the common-neighbor bound, reduce $v/u$ and $v/w$ individually. Dividing their two numerators by their gcd and repeating for their denominators gives the required coprime quotient directly.
- In the linear part we retain both factor cutoffs in the weight $F_K$. Swapping factors then gives the same sum exactly. For a quadruple with lcm $n$ and product $V$, its occurrence count $c$ satisfies $(cn)^4\le K^4 V$. Since $n\le V$, its contribution $c/\sqrt V$ is at most $K/n^{5/4}$. At most $\tau(n)^4$ quadruples have this lcm. A subpower estimate for $\tau$ from the pinned PrimeVariance dependency now suffices. No Euler product is needed.
- The common-neighbor estimate also covers equal centers. A singleton instance of the fourth-moment estimate bounds the corresponding diagonal cost. This gives the threshold estimate directly in eighth powers, even when the real cutoff is smaller than one.
- Below the splitting scale, sum the reciprocals of heights on the two triangles of an integer square. Above it, shells of ratio 16 have costs decreasing by a factor two. Neither subset needs to be nonempty or larger than the other in the final estimate.
- For the operator norm, group coefficients by magnitude in intervals of ratio 32. The mixed exponents give a geometric kernel of ratio $1/2$ on the level indices, without sorting the coefficients. The resulting bound also applies to complex matrices dominated entrywise in absolute value by the GCD kernel. The explicit absolute constant has not been optimized.

## §9 · An algebraic proof of Lemma 9.3

Write $s(x)=x+\gamma$, where $\gamma=z/d$ is the shift in the article. The polynomial $P(x)-c\,s(x)^r$ has degree at most $r-2$. For any pair $(m,n)$ and a fixed base pair $(u,v)$ with the same ratio, expanding $P(m)P(v)=P(u)P(n)$ bounds
$$ |(s(m)s(v))^r-(s(u)s(n))^r| \ll_P Y^{2r-2}. $$
Both bases exceed $(Y/2)^2$ for large $Y$. Factoring the difference of powers gives $|s(m)s(v)-s(u)s(n)|\ll_P 1$. Multiplication by $d$ already makes the difference integral since the terms in $\gamma^2$ cancel.

Each of the boundedly many integer values places the solutions on one affine line $m=an+b$ with $a>0$. On that line $P(an+b)-wP(n)$ has degree at most $r$. An identity would preserve the set of complex roots under $x\mapsto ax+b$. Iterating simultaneously on two distinct roots forces $a=1$, and the leading coefficients then give $w=1$. Thus each line contains at most $r$ solutions. This proof works on the full dyad without derivative estimates or subdivision into smaller boxes. Both the hypothesis on the roots and the exclusion of ratio one are retained.

## §9 · Theorem 9.2 and an explicit logarithmic exponent

- A single scale threshold gives positivity and pairwise distinctness of the polynomial values. For distinct integer arguments, the gap between the shifted leading powers dominates the sum of the two error bounds. Ratios in any subset divided by a common divisor lift to ratios on the original dyad. This includes the empty subset and a divisor of one.
- The weighted matrix bound follows from a separate general estimate, `RatioBound.divisor_norm`, for **any** distinct positive integers at most $N$ satisfying the ratio multiplicity hypothesis. The diagonal is removed. Bound the sum of squared off-diagonal entries by
  $$D\left(\sum_{1\le n\le N}\frac{\tau(n)^{2A}}{n}\right)^2.$$
  This drops the comparability restriction on the two parts of the reduced ratio. For nonnegative integer $k$ one has $\tau(n)^{k+1}\le\sum_{ab=n}\tau(a)^k\tau(b)^k$ by submultiplicativity. Taking harmonic sums and iterating gives the exponent $2^k$ on $1+\log N$. Hence $C_A=2^{\lceil2A\rceil}$ suffices for the operator norm in (Ggeneral). No optimality is asserted. For $A=0$ the uniform bound comes separately from Theorem 9.1.
- The threshold in `polynomial_norm` is independent of the weight as well as of the subset and divisor. The conclusion uses the original positive-weight range. The intermediate harmonic and weighted matrix estimates also cover negative real weights.

## §3 · A cumulative proof of the law on the units

In Lemma 3.1, start at conductor $f$ and independently include each prime dividing $q$ but not $f$ with probability $1/p$. For every $e\mid q$, the resulting denominator divides $e$ with probability
$$\mathbf 1_{f\mid e}\prod_{p\mid q,\,p\nmid e}(1-1/p)
=\mathbf 1_{f\mid e}\frac{\varphi(q)e}{q\varphi(e)}.$$

This identity lets us compare the two expansions after summing over **all** denominators dividing $e$. On the additive side the frequencies are the multiples of $q/e$. On the multiplicative side the characters are precisely the lifts from modulus $e$. The two orthogonality relations give $e/q$ times the same congruence indicator on units. Induction on the divisors recovers the individual blocks. Summation over $d>D$ and subtraction from the conductor cutoff proves the claimed formula for arbitrary real $F,D$, including $q=1$.

This proof bypasses the induced Gauss sum calculation for this lemma. Separate estimates of the blocks are still needed later in the paper. The unit hypothesis on $mn$ is retained.

## §3 · A smaller moment for the divisor-weighted sieve

The little-divisor inequality used in Lemma 3.2 admits the stronger bound
$$\tau(f)\le 2^{k-1}\sum_{d\mid f,\ d^k\le f}\tau(d)^k\qquad (k\ge 1).$$
For a divisor $t$ with $t^k>f$, take the largest $d\mid t$ with $d^k\le f$ and a prime $p\mid t/d$. Then $(dp)^k>f$ and $\tau(dp)\le 2\tau(d)$. If $t^k\le f^{j+1}$, the remaining factor $t/(dp)$ has $k$-th power at most $f^j$. The last factor lies below the threshold already. This replaces the exponent $2k-1$ and the coefficient $2^k$ in the printed bound. Both versions are checked.

For moduli with common divisor $d$, the common grid of two reduced fractions has denominator at most $4R^2/d$. Using the smaller moment above gives a logarithmic exponent $2^k$ for the primitive estimate. The binary interval tree costs two further powers. The final induced bounds have explicit constants, with $1+\log(2X)$ as the logarithmic factor and exponents $2$ and $2^k+2$. The dependence on the two weights is isolated in $D_1D_2$.

The allowed set can be any divisor-closed support. Extend the weight by zero using `restrict_weight`. The proofs permit dropping further moduli from the outer sum and allow $k=1$ in the weighted case. The printed range $k\ge2$ follows directly.

## §4 · Removing the logarithmic loss from Lemma 4.1

For $\varepsilon\ge 0$, $a\ge 2$ integral and $2^a\varepsilon\ge1$, the Lean proof gives
$$\mathcal A_q(Y,\tau^a)\le (56M+8Yq^\varepsilon)M.$$
It also works for arbitrary pairwise disjoint coefficient sets in the dyad. This removes the factor $\log(2q)$ and allows a smaller exponent than $\lceil4/\varepsilon\rceil$.

Here is the arithmetic argument. For $F\ge0$ supported up to $U\ge1$, let
$$B(q)=\sum_{d\mid q}F(d)\tau(q/d)^{-a}.$$
If $p^v\parallel s$ with $v\ge1$, removing this entire component multiplies $\tau(s)^{-a}$ by $(v+1)^a\ge 2^a v$. Weighting by $\log p$ and extending the sum to all prime powers gives
$$2^a\log s\ \tau(s)^{-a}\le\sum_{t\mid s}\Lambda(t)\tau(s/t)^{-a}.$$
When $q>Uq^\varepsilon$, every contributing $s=q/d$ satisfies $2^a\log s\ge\log q$. Thus
$$\log q\ B(q)\le\sum_{t\mid q}\Lambda(t)B(q/t).$$
The weights on the right sum to $\log q$, and $\Lambda(1)=0$. Induction reduces the bound to the largest unweighted grid sum at a divisor $l\mid q$ with $l\le Uq^\varepsilon$. Take $U=2Y$ and apply the large sieve on this single grid, where the spacing is at least $1/l$. For $2Y<1$ the dyad is empty.

The change applies to the grid estimate. Other sources of logarithmic losses in the comparison theorem remain.

## §§3–4 · Block normalization and shared code

The definitions of the two kernels are identified with the corresponding expressions in [KloostermanNumerators](https://github.com/Vulkin-prog/kloosterman-numerators-lean/tree/10eb0438cc093ea16e70c6c03ead90046f72bcfa), including nonunit first inputs and arbitrary representatives of the class. The existing additive inversion and induced-character Gauss bound then apply directly.

The Lean blocks are $q$ times the blocks of the paper. They use the sign $\mathbf1_{d\le D}-\mathbf1_{f\le F}$, equal to the printed difference. The character support constraint $f\mid d$ is retained before summing over denominators. For $d\sim Y$, the cost in (block), after moving the normalization to the left, is explicitly bounded by $2Z^2R/Y$, with the common logarithmic allowance $Z$ of `FreeNumerator.Logs`. This $Z$ is independent of the multiplicative tilt of Lemma 3.2.

## Theorem 1.1 · The two upper bounds

The length split can be made uniform for $X\ge1$. Choose an integer $k\ge2$ with $k\eta\ge 2(3/2+\eta)$. Put $s=X^{1/k}$. Then $M\ge N^{1/2+\eta}$ implies $M\ge\sqrt N s^2$.
For $R\le\sqrt N s$, the common grid bound with $\varepsilon=1/k$ costs $q^\varepsilon\le2s$ and hence $Rq^\varepsilon\le2M$. For $R>\sqrt N s$ we have $N\le R^{2-1/k}$, considering $R\le X$ and $R>X$ separately. This establishes the second estimate without a lower threshold on $X$. The loss in powers of the logarithm is explicit but has not been optimized.

For the first bound, the same weighted square estimate applies for every $p\in[1,2)$. Hölder's inequality costs the divisor moment of order $p/(2-p)$. The last cells of the monotone-region decomposition contain at most one integer. Intersecting the partner interval with its height condition gives exact rectangles at the last depth as well.

The formal bounds use the allowance $2^{21}\log(2X)$ from the previous formalization. Both exponents are uniform in the lengths, cutoffs, coefficients and regions. The lower bound (three) is a separate assertion.

## §10 · An elementary supply of conductors and one common index

- Use $H(q)=\sum_{d\mid q}d^{-1/2}$. Its first moment up to $Y$ is bounded by $Y\zeta(3/2)$ and $H$ is submultiplicative. For positive $q$ we get $\varphi(q)H(q)^4\ge q$. For odd positive $r$ the analogous inequality holds for the number of primitive characters. The latter follows prime power by prime power including repeated factors.
- In the unit count, bound the floor error at divisor $d$ by the geometric mean of $1$ and $J/d$. This gives the uniform bound $\sqrt J H(q)$ for the error in replacing the count by $J\varphi(q)/q$. No comparison to an auxiliary prime product is needed.
- Restrict $r,s$ separately by an absolute upper bound on $H$. This supplies many suitable $r$ in both short intervals of the first example, and at least $Q/96$ representations in the other two. It removes the prime number theorem in the first example and the squarefree restriction in the others.
- Choose one $n_0$ by averaging the representation count over $n\sim N$. The total multiplicity remaining after imposing coprimality is at least $\delta Q/192$. This selection avoids an extra primality condition while preserving a common second coefficient vector. The constants are explicit and deliberately coarse.

## §§1, 10 · All three lower bounds

- The three constructions use the original normalization, full rectangles and one common second sequence. The first is a lifted primitive character test. The next two use the common index obtained by averaging. Their squared moments are each at least $\delta^6/768$ times the corresponding term in the target.
- For $D>F$ the last construction uses the power of two in $(M,2M]$. With $q'$ the odd part of $q$, take the explicit class $(m_0+q')n_0$. An identity for cumulative divisor sums verifies the exact pairing of denominators $r$ and $2r$. In particular the convention on nonunit $m$ is used in this proof.
- Taking the largest of the three witnesses proves the lower bound with absolute constant $\delta^6/2304$. A separate argument bounds the supremum using (first) at $p=1$. The formal statement of (three) includes positivity of the common threshold and constant. The large numerical threshold reflects the elementary choice of good conductors. No optimality is claimed for its value.

## §9 · Restricted projections in Proposition 9.4

- The projection keeps an arbitrary set of conductors. The identity `Tsum_univ` checks the normalization and recovers the original discrepancy with all conductors included.
- For each conductor choose a modulus maximizing the primitive energy after inclusion and exclusion. The large sieve on disjoint intervals applies to these choices simultaneously. This gives a common majorant without writing a sum over all tree nodes in its definition.
- In both Gram matrices, the pair of complementary factors lies on one rational ray. Dividing by the common gcd gives its reduced numerator and denominator. Summing over the possible gcds and bounding the two coordinates separately yields the desired squared estimate by multiplication. No separate gcd and lcm matrix arguments are needed.
- The proof gives an explicit logarithmic power for either ratio hypothesis. It includes a corollary for $|\beta_n|\le 1$, in particular signs. The numerical exponent is a convenient upper bound.

## §9 · Extension of the example after Proposition 9.4

For any integer $k\ge2$ and $P(n)=n^k+1$, every positive ratio different from one occurs **at most once** on a single dyad of arguments. This also holds on a single dyad of values. The latter is the condition used for moduli or conductors in Proposition 9.4.

The degree two argument in the article recovers $xy+1$ from the integer part of the square root of $P(x)P(y)$. In higher degree one recovers $xy$ instead. Indeed for $x<2y$ and $y<2x$ one has $x\le y^2$ and $y\le x^2$, hence

$$
(xy)^k \le (x^k+1)(y^k+1)< (xy+1)^k \qquad(k\ge3).
$$

Equal products now give the same product and sum of the two powers. This proves uniqueness of the unordered pair. In particular the restricted estimate with bounded second coefficients is uniform in $k$, including its implied constant. On a dyad of values the same uniformity holds for the unweighted GCD matrix. These are additions to the formalization and are separate from the published statements.

## §2 · Weak profiles and the entropy formula

The variational identity of Lemma 2.2 holds for arbitrary finite positive Borel measures on the closed half-line. The code includes singular measures and infinite first moments. It allows zero class intensities for this lemma. Weak compactness holds for every fixed upper bound on the first moment.

The proof scales the positive test by dividing it by `u`. Both reference densities are then integrable on the whole half-line in the finite-moment case. A regularized ratio of square roots in `[ε,1/ε]` has pointwise excess at most `ε(a+b)` for densities `a,b`. On the singular part one takes `ε`. A single continuous approximation for the combined finite control measure suffices, with clipping after approximation and a prescribed limiting constant. This avoids the endpoint interpolation in the article. Outside the budget, a common compact truncation of `u` detects the excess even for divergent moments.

## §§1, 2 and 8 · The optimization step

The same proof of the deficit identity works for all real `t` when `z>0` and `z+t>0`. This covers the parameter range needed later for the mass constraint. The singular and absolutely continuous parts are treated separately, using the exact first moment of the proposed maximizer. The resulting gap is uniform over any closed set missing it. The cost integral and its scaling in the total intensity are evaluated separately.

These are results on the continuous variational problem. Theorem 2.1, proved separately for each model, justifies passage from sums over integers to this continuous problem.

## §8 · Sharp constants for the entropy at fixed mass

Write $P_c(r)$ for the maximum of the one-class entropy over all profiles of first moment at most one and mass $0<r<1$, and put $d=r-1/2$. The following strengthening concerns the continuous problem.

$$\frac{81}{20}d^4\ \le\ 2-3d^2-P_c(r)\ \le\ 20d^4.$$

Both constants are optimal. The left one is forced at the centre, and the right one is approached as the mass tends to zero or one. More precisely, the difference between the middle expression and the left side lies in $[0,(256/3)d^6]$. This gives the quartic coefficient and an explicit uniform remainder of order six in place of the local fourth-order error in v1.

The proof first obtains strict decrease of $h_t$ by uniqueness of the maximizing measure. No Hessian computation is required. For $t>0$ the parameter $x=(1-\lambda_t)/(1+\lambda_t)$ belongs to $(0,1)$. Two polynomial estimates for $(1-x^2)\operatorname{arctanh}(x)/x$ give the global bounds. The other half follows by symmetry.

For the projection sums, [`Transition.variational`](../ConductorCutoffs/TransitionLower.lean)
proves both inequalities of Theorem 2.1. At order $p=2/(1+t/H)$ with
fixed $t\ge 0$, the lower limit on an open set is at least the supremum
there of entropy minus $t$ times mass. The upper limit on a closed set
is at most the corresponding supremum. The exponent is the logarithm
of the supremal squared $p$-mean divided by $S$, with the sum normalized
by $Q$. The prime classes satisfy the disjointness and counting
hypotheses of §2.

The [boundary hypotheses](../CutoffsChallenge.lean#L550) fix a nonzero
integer $a$ and $\delta>0$. As $y\to\infty$, eventually $V=e^y$ is
integral and $V^{1+\delta}\le Q\le V^3$. Take $M=V$, $N=V^2$ and
$F=D=V$. The modulus predicate must accept every squarefree integer
coprime to $a$ of one chosen Möbius sign. The sum uses only admissible
moduli in $(Q,2Q]$ satisfying that predicate. The data class must
contain the common signs of §1 on the full rectangle for some first
support containing all primes in $(V,2V]$ and contained in that dyad.
The second support is the full second dyad. These signs satisfy the
two Fourier bounds and use residue $a$ on moduli coprime to $a$ and
residue $1$ elsewhere. The predicates, sign class and first support
may vary with the scale.

For all primes and $t=0$, [`Transition.local_mass`](../ConductorCutoffs/TransitionLower.lean#L77)
applies [`Profiles.Bounds.local_mass`](../ConductorCutoffs/ProfileLimits.lean#L82)
to these proved bounds and the monotonicity of the projection rate. On
a nontrivial limiting filter and for $0<r<1$, first take the lower or
upper limit as $y\to\infty$ in the band $|\mathrm{mass}-r|<\eta$.
Then let $\eta\downarrow0$. Both limits equal $P_c(r)$. This proves
Corollary 8.2 for the arithmetic sums under the hypotheses above.

## §5 · Passing from prime classes to integrals

The proof of (int-primes) uses the counting hypothesis in §2. For all primes together this hypothesis follows from Mathlib’s prime number theorem. Abel summation gives an estimate uniform in both endpoints. On a fixed logarithmic window, subdividing into intervals with small oscillation suffices for arbitrary continuous tests. On the tail, dyads starting at $A$ give an explicit bound of order $1/A$.

This proves convergence of the full series, including its summability for sufficiently large $y$. It also allows a moving upper endpoint $y^{B(y)}$ for any $B(y)$ tending to infinity. The bound for the truncated sums from above is uniform even without a growth assumption.

## §5 · Higher powers and the second cost

For the auxiliary tilt Z(p) = log(3p)^(1/4) the first induction cost is reduced to its linear prime terms with an explicit error bounded by 1536 times the prime harmonic sum in the exponent. The reduction only needs the two local ratio bounds in `Euler.Conditions`. In particular it works for multiplicities without a squarefree restriction. The second cost is uniformly subexponential on every fixed power range. A direct Chebyshev recurrence on the intervals (y/4,y] and a split at y give explicit estimates without an auxiliary asymptotic for primes in the selected classes.

## §2 and §5 · Empirical profiles and the three Euler estimates

The measures are finite sums of Dirac measures. The pairing with a test is computed exactly, retaining all prime-power multiplicities. On the allowed integers the mass and first moment have the stated factorization formulas. Both first-moment cutoffs hold for y > 1.

The proof of Lemma 5.1 gives a single eventual bound for every error tolerance, simultaneously for all X ≤ V^A and N ≤ X. The cost on forbidden primes is extended by the zero test, and the induced weight is then set to zero on forbidden integers. The cancellation in (firstEuler) actually works on every positive integer up to V. The same induction bound applies to the neutral perturbation, so the first factor of (matrix-upper) follows without a new Euler product.

## §5 · Matrix upper bound

The totient decomposition gives both positivity and a Cauchy bound. The proof passes explicitly between the real quadratic form and the complex Euclidean operator norm. A partition into k classes costs at most k in the operator bound and has one class retaining at least 1/k² of the full quadratic form. For a closed restriction on the empirical measures, compactness supplies a fixed finite collection of dual tests. The resulting estimate holds for every subset of allowed indices up to V. In particular no lower cutoff, squarefreeness or parity condition is needed for this half of the result. The logarithm of zero is treated as minus infinity.

## §5 · Exponential moments before interpolation

The grid estimate and the identity for the character charge are combined with the sieve for arbitrary positive multiplicative weights. One can first enlarge the conductor sum to the full dyadic block. This includes f up to 2V. The proof checks that the doubled cutoff has the same exponential cost, so no support issue arises from the enlargement.

The tilted estimate holds for general lengths and arbitrary monotone regions. At the boundary the upper bound (mgf) holds for 1 ≤ Q ≤ V³. This dispenses with the lower power bound on Q in this direction. The neutral trial yields (uniform) for general lengths.

## §5 · Scarcity and one interpolation over the whole restriction

For any 0 < δ < 1 the weight y^((1−δ)k(q)) has mean at most exp(εy) for large y, for every ε > 0. The proof uses the elementary majorant 2Q/q in the dyadic range and a completely multiplicative Euler product. It requires no pointwise divisor expansion.

The cardinality estimate (scarcity) follows. In the proof of (upper-set) it is simpler to keep the exponential moment itself. For the finite set of dual tests, the extra factor exp(−(1−δ)tS|ν|) can be included before summing, at a loss of at most 4tδ in the exponent divided by S. A single Hölder step then cancels this factor. It works also when t = 0. This avoids separate mass neighborhoods and the case split near mass zero. The bound is uniform over all further restrictions on moduli and data.

## §6 · Deterministic estimates for finite prime sets

The resonator computation keeps separate local tilts on the first integer and on primes belonging only to the second. Its four local choices give the exact product, including the normalization. An exponential estimate for any bounded additive test replaces the computation of pairwise variances. It permits simultaneous restrictions by a finite collection of tests. The proof also gives finite bounds for remote pairs, for pairs with many new primes, for the parity and interval partition, and for the largest coefficient.

## §6 · Uniform selection estimates

For a fixed lower bound on the leading prime sum, every strictly smaller exponential rate is retained by a single set of indices, with the original normalization. The theorem allows the set of bounded tests to depend on y, subject to a fixed cardinality bound. For primes up to y^B and quotient cutoff exp(σy) the power saving is explicit, c = σ/(8B). The peak bound has no residual error once log y exceeds the square of the fixed local amplitude bound. Instantiating these inputs for an arbitrary profile is a separate step.

## §6 · Profiles on a finite mesh

A bounded first moment makes weak neighborhoods testable by finitely many
bounded continuous probes, even after multiplication by admissible integers
of sufficiently small additional empirical mass. On each interval the
Cauchy–Schwarz inequality against logarithmic measure bounds the original
affinity by the geometric mean of the full cell mass and the reference
mass. This directly accommodates atoms, including an atom at 1. Target
intervals are left closed and prime intervals are right closed. The
oscillation estimate covers both endpoints. These estimates replace the
approximation in L¹ by a one-sided estimate adapted to the lower bound.

## §6 · Direct selection at any finite profile

Give cell $I$ in class $j$ the level
$\sqrt{\alpha\nu_j(I)/(b_j\int_I du/u)}$ with $0<\alpha<1$, then multiply
it by $S/\sqrt p$. These levels simultaneously realize the cell masses
up to scaling and give at least the truncated entropy times $\sqrt\alpha$.
Use signed additive tests for the cardinality, the right endpoints and
a finite family of weak coordinates. The same choice works on all sufficiently
large scales. It remains valid for singular targets and avoids a separate
density-approximation theorem. The truncation and the scale can depend on the
strict entropy threshold. This variant does not specify the original
pointwise formula for a fixed step density.

## Lemma 6.1 · Pointwise weights on a fixed partition

The original choice $R_p=(S/\sqrt p)\sqrt{u_p g_j(u_p)/b_j}$ also works.
Use the continuous extensions on the intervals open on the left and closed
on the right. A common partition accommodates independent jumps between
intervals. This includes step functions and allows piecewise continuous
nonnegative densities. The partition, support bound, window, parity
condition and constants in the two error estimates are fixed before
taking the lower exponent to the entropy. The peak bound has no extra
$o(y)$ term. The version for arbitrary profiles above uses a different
order of quantifiers.

## Theorem 2.1 · Matrix lower bound

The dilation uses a prime in a proportional interval and a common factor
chosen from 1 and a fixed allowed prime. The factor may vary at each scale.
This gives a single estimate uniform even over changes in the prescribed
Möbius sign. In fact any additional restriction containing a full squarefree
Möbius class works. The case of ordinary primes uses the prime number theorem
from Mathlib. For general classes the counting assumption is explicit.

## Lemma 7.1 · A deterministic remainder

The primitive kernel is a real divisor sum. Identification with the
primitive character sum uses the character orthogonality proved in
PrimeVariance. CRT separates common and unmatched primes in the
absolute product estimate. A full-period bound for the remainder of
any real dyadic interval works without a uniform bound on the function.
The result holds for all $M\ge V$ and $N\ge V^2$. The average of the
exceptional term is at most $6\exp(-cy)$ with exactly the saving from
Lemma 6.1.

## §§7–8 · Conditioning and elementary sign moments

If averaging a complex random variable over the first group of signs gives a
linear form in the second, its first absolute moment is at least the Euclidean
norm of the resulting coefficients divided by $\sqrt3$. This follows from
the fourth moment for the linear form and convexity of the norm under the
first average. It needs no degree bound in the first group. For upper tails
a two-point comparison gives the centered moment bound for all prescribed
means, including deterministic signs. A weighted Jensen estimate handles
the bilinear case. These are finite statements for use in the transfer.

## §7 · Truncation and the two Fourier sums

The last prime ranges over the eligible primes in the closed interval
$[3V/(5D),7V/(10D)]$. We bound the collision count by taking the
product of the distinct primes dividing $mn-a$. The argument works
throughout $V \le M \le V^2$. The loss in the truncation exponent
can be taken to be a factor of two. For both Fourier sums one can
take $\zeta=\min(1,(1-\theta)/4,c/2)/10$ with $c$ the exponent of the
deterministic error. The bounds hold simultaneously for the expectations
at every real frequency. Selecting signs with a uniform Fourier bound
requires the separate argument in §8.

## §7 · Main coefficient in the discrepancy

The proof of (RR) evaluates two conductor fibers on the full common
modulus. A character on that level vanishes on the nonunits. The
calculation retains the factor $\varphi(q)/q$ on the diagonal. For
the error it suffices to show that a simultaneous progression has
at most one representative in a period, even when it is empty.
The resulting bound is $2rf\,\tau([q,f])$.

The proof of Lemma 7.3 uses $q\le\varphi(q)\tau(q)$, by the divisor
sum for $\varphi$ and divisibility of the totients. For nonunit $m$
it counts additive frequencies with denominator $d$ using the multiples
of $q/d$. This bypasses the permutation of the Ramanujan sum. There
are at most five discarded prime indices when $q\le e^{5y}$. The
normalized squared error in §8 is uniform in $q$, with an explicit
$V^{\theta-1+2\varepsilon}$ bound for sufficiently large $V$.
The conditional moment argument now acts directly on the discrepancy
and the main coefficient. The auxiliary cancellation example (m-cancel)
is separate from this proof.

## §7 · Mean and maximum of the main coefficients

The map $(\ell,d)\mapsto \ell d$ is injective on the relevant product
because every last prime is coprime to every initial index. This gives
the $\tau(q)^2$ factor in (Amax). At the index set $\{1\}$, counting
large prime divisors gives the sharper $O(y)$ bound.

A last-dyad conductor has the exact multiplier
$\prod_{p\mid q,\,p\nmid f}(1-1/p)-1$. We fix two small admissible primes
coprime to the offset. The first is compulsory. The second determines
the Möbius sign before the last free prime is chosen. Only two new
large primes can enter the profile in addition to the gap between
the two selected indices. Counting the resulting moduli pair by pair
proves (cross) and a lower bound for (Amean) of a constant times
$y^{-3}$ times the retained quadratic form. The constant works for
either sign, including choices depending on the scale.

## §7 · Cancellation when all first indices are used

The supporting identity (m-cancel) now follows from cumulative
denominator blocks. We lift a unit modulo the least common multiple of
two conductors to a unit at the full period. For a denominator $d$,
the cumulative sum has zero correlation if $f\nmid d$. Divisor
inversion gives the same vanishing for the exact block. Only $d=f$
can remain below $V$ because $f>V/2$. This argument works for arbitrary
$m$, including nonunits. The mean over a complete period of $m$ then
vanishes exactly.

## §8 · A sharper transfer to signs

Lemma 8.1 holds with a loss of order `y^(3/2)` in place of `y²`. A single supporting linear functional for the vector of square roots of the main energies works throughout. Its nonnegative weights satisfy a uniform second-moment budget on any restricted set of moduli, including at the endpoints 1 and 2. Conditioning gives the initial lower bound. Cauchy–Schwarz and the uniform estimate pay for the removed rows. Explicit high moments and a trigonometric grid exclude the bad choices at both stages, including biased rounding. The pointwise threshold is proportional to `y √y`. This accounts for the improved power.

The first support can be any prescribed subset of the interval containing the primes. In both sequences a single choice works for all moduli in the average and all real frequencies. The theorem uses the same lower threshold for the input norm, with a fixed constant in the exponent.

## §§1, 2 and 8 · Projection profiles and the local exponent

The complete variational principle holds for either the GCD matrix or the projection moments. For the latter, the proof gives the lower bound in an open set directly at any tuple with total first moment at most one. A strict threshold leaves room for the cell approximation, the maximum estimate and the logarithmic factors. This includes tuples with atoms. It also works when the length M varies up to V times an exponential in S with fixed coefficient.

On the boundary, the ranges of moduli, required Möbius sign and permitted support can all vary along the limiting filter. The normalization is always by Q. In addition to both sign classes, the results hold for any intermediate class containing the common signs on a permitted support. This gives (near-two) for the actual supremum, as well as equality of the inner lower and upper limiting exponents after the width of the mass band tends to zero.

## §1 · One polynomial lower bound across the entire range of orders

Take the singleton resonator at 1. The transfer and the bounds on the mean and maximum of the squared main coefficients now give a single lower bound `k/y^10` for the squared moment, valid simultaneously for all orders in [1,2]. The same conclusion holds for every fixed family of prime classes of positive density considered in the paper. At orders below two the upper bound is `7 (2^23 y)^firstLoss(p)`, with the loss exponent specified in the comparison proof. The threshold on y is uniform even as p approaches two. The upper exponent still depends on p.

## §1 · Longer first intervals

For every fixed positive ξ up to and including 2, the loss can still exceed any fixed power of the logarithm at the stated ceiling and square-root scale. In fact for each d below ξ the loss is at least `exp(d S)` for all sufficiently large V. This holds for every permitted first support and either Möbius sign, with the original normalization by Q. The estimate before specializing to the ceiling works uniformly between V and the ceiling and throughout the corresponding extended range of Q. The hypothesis on the gap between the lengths in the upper bound stays essential.

## §2 · Exponential concentration

For every closed set missing the optimizer, the fraction of weight there is at most `exp(-c S)` for some positive c. This applies to every sequence of data attaining the sharp projection rate. The conclusion uses the original sampling weights, including at the varying orders p. The implication needs only Q between 1 and the full length.

For the matrix, the proof includes positive semidefiniteness as a complex matrix and existence of a normalized top eigenvector on every nonempty positive index set. Every such eigenvector satisfies the stated concentration bound. The finite estimate compares the squared mass of the restriction to the ratio of the two spectral norms.

## §2 · The two distribution formulas

Both prime-factor statistics use the multiplicity in the factorization of the sampled integer, with strict lower endpoint y and inclusive upper endpoint `y^B`. Compact continuous functions on each side of the indicator justify testing on the closed interval. At zero tilt the exact integrals give the fractions `(1-1/B²)/2` and `1-1/B` multiplied by each class's share of the total prime density. The result includes B = 1. For every fixed positive tolerance, both tail probabilities decay exponentially on the scale S.

## §2 · Reduced residue classes

The PNT for arithmetic progressions in Mathlib supplies the counting
hypothesis for any collection of distinct reduced residue classes.
The example after (distribution) is proved separately for the two odd
residues modulo four, with the option of assigning 2 to the first set.
For primes in the class 1 alone, both the spectral norm and the second
moment have the factor √2 in their logarithms.

## Scope of verification

The 19 numbered statements are proved in the library. There are 45 independent comparison targets. The [comparison table](statements.md) distinguishes the two lists. The changes above concern the reasoning recorded in Lean. No change has been made to the published article.
