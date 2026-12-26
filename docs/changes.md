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

Theorem 9.1 and Lemma 9.3 are proved. Theorem 9.2 and the conductor estimates remain open. The changes above concern the reasoning recorded in Lean. No change has been made to the published article.
