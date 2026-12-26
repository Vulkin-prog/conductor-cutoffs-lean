# Changes from version 1

## §9 · Proof details

- The single-center estimate counts all admissible pairs of representatives on arbitrary sets of numerators and denominators. Primitive representations are unnecessary there. For the common-neighbor bound, reduce $v/u$ and $v/w$ individually. Dividing their two numerators by their gcd and repeating for their denominators gives the required coprime quotient directly.
- In the linear part we retain both factor cutoffs in the weight $F_K$. Swapping factors then gives the same sum exactly. For a quadruple with lcm $n$ and product $V$, its occurrence count $c$ satisfies $(cn)^4\le K^4 V$. Since $n\le V$, its contribution $c/\sqrt V$ is at most $K/n^{5/4}$. At most $\tau(n)^4$ quadruples have this lcm. A subpower estimate for $\tau$ from the pinned PrimeVariance dependency now suffices. No Euler product is needed.
- The common-neighbor estimate also covers equal centers. A singleton instance of the fourth-moment estimate bounds the corresponding diagonal cost. This gives the threshold estimate directly in eighth powers, even when the real cutoff is smaller than one.
- Below the splitting scale, sum the reciprocals of heights on the two triangles of an integer square. Above it, shells of ratio 16 have costs decreasing by a factor two. Neither subset needs to be nonempty or larger than the other in the final estimate.
- For the operator norm, group coefficients by magnitude in intervals of ratio 32. The mixed exponents give a geometric kernel of ratio $1/2$ on the level indices, without sorting the coefficients. The resulting bound also applies to complex matrices dominated entrywise in absolute value by the GCD kernel. The explicit absolute constant has not been optimized.

Theorem 9.1 is proved. The polynomial specialization and the conductor estimates remain open. The changes above concern the reasoning recorded in Lean. No change has been made to the published article.
