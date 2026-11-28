# A larger torus block for three-term progression-free sets

Aptifold · Paul Wishall · November 28, 2026

Developed with assistance from OpenAI Codex.

Let $r_3(N)$ be the largest size of a subset of $\{1,\ldots,N\}$ containing no nonconstant three-term arithmetic progression. We construct a two-dimensional torus block of area
$$
\alpha=\frac{6-\sqrt6}{12}=0.295875854768\ldots
$$
and obtain, with natural logarithms,
$$
r_3(N)\ge \frac{C\,N}{(\log N)^{3/2}}\exp\!\left(-2\sqrt{\log(1/\alpha)\log N}\right)
$$
for an absolute constant $C>0$ and all sufficiently large $N$. The leading constant is about $2.2070934$. The exact constant in the Elsholtz–Hunter–Proske–Sauermann construction is $2\sqrt{\log(24/7)}$, about $2.2200394$. This improves that lower bound. The ratio-one asymptotic asked for in Erdős Problem 142 remains open. This proof note awaits independent mathematical review. [Elsholtz et al., Theorem 1.1 and Proposition 2.2](https://arxiv.org/html/2406.12290v1)

## 1. The block

Use $(t,u)$ as coordinates of $\mathbb T^2=(\mathbb R/\mathbb Z)^2$, with $t$ represented in $[0,1)$ and $u$ in $[-1/2,1/2)$. Fix a slope $1\le s\le 3/2$ and set $c=1/2-s/3$. Define the widths
$$
a(t)=\min\{1/2,c+st\},\qquad
h(v)=\min\{s/3+2sv,\ 1/2,\ 2s/3-2sv\}.
$$

For $0<\epsilon<1/2$ take the union $T_\epsilon$ of the following bands. All arc inequalities are strict.

| First coordinate | Allowed second coordinate | Total fiber width |
| --- | --- | --- |
| $0<t<1/2-\epsilon$ | $\lvert u\rvert<a(t)/2$ | $a(t)$ |
| $t=1/2+v,\ 0<v<1/3$ | $\lvert u-\sigma/4\rvert<h(v)/4$ for $\sigma\in\{-1,1\}$ | $h(v)$ |

The gap of length $\epsilon$ separates the two bands. We may also omit the vertical lines where the width functions change slope. They have zero area.

The low width reaches $1/2$ at $t=1/3$, giving area $1/4-s/18$ before removing the gap. The high width reaches $1/2$ at $v=1/(4s)-1/6$, leaves the plateau at $v=1/3-1/(4s)$, and vanishes at $v=1/3$. Its area is the rectangle of area $1/6$ less two triangles of areas $c^2/(4s)$ and $1/(16s)$. Thus the total area before the gap is
$$
A(s)=\frac12-\frac{s}{12}-\frac{1}{8s}.
$$
At $s=\sqrt{3/2}$ this gives $\alpha$. Since $2\sqrt6<5$, $\alpha>7/24$. For an entirely rational instance, $s=6/5$ gives $A(s)=71/240>7/24$. The gap removes at most $\epsilon/2$ from either construction.

## 2. An upward wrap cannot occur

Suppose $X,Y,Z\in T_\epsilon$ satisfy $X+Z=2Y$ in the torus. Write their coordinates as $(t_i,u_i)$. The first-coordinate range forces $t_X+t_Z-2t_Y\in\{-1,0,1\}$. An upward wrap means $t_Y=(t_X+t_Z)/2+1/2$. Then $Y$ is high, with $t_Y=1/2+v$, and $t_X+t_Z=2v<2/3$. At most one endpoint can be high.

Let $d_{\mathbb T}$ be circular distance with circumference one. The two high arcs both have doubled second coordinates within $h(v)/2$ of $1/2$ modulo one.

**Two low endpoints.** Here
$$
d_{\mathbb T}(u_X+u_Z,0)<\frac{a(t_X)+a(t_Z)}2\le c+sv.
$$
The circular distance from $2u_Y$ to zero is greater than $1/2-h(v)/2\ge c+sv$. The second-coordinate congruence fails.

**One high endpoint.** By interchanging the endpoints take $t_X=x$ low and $t_Z=1/2+q$ high, so $x+q=2v-1/2$. If $Z$ lies in the arc centered at $\sigma/4$, then
$$
d_{\mathbb T}(u_X+u_Z,\sigma/4)<a(x)/2+h(q)/4.
$$
The distance from $2u_Y$ to $\sigma/4$ is greater than $1/4-h(v)/2$. The three defining bounds on the widths give
$$
\begin{aligned}
a(x)+h(q)/2+h(v)
&\le c+sx+(s/3+2sq)/2+2s/3-2sv\\
&=1/2.
\end{aligned}
$$
This excludes the congruence. The rising edge $s/3+2sv$ leaves enough room for the new high fibers by limiting the sums of mixed endpoints.

## 3. An energy that grows away from the midpoint

Define the offset $w$ as $u$ in the low band and $u-\sigma/4$ in the high arc centered at $\sigma/4$. Put $G=w^2$, so $0\le G\le1/16$, and define
$$
F_\epsilon(t,u)=6\epsilon^{-2}t^2+8G(t,u).
$$
For any function $H$ write $\Delta H=H(X)+H(Z)-2H(Y)$. We claim
$$
\Delta F_\epsilon\ \ge\ (t_X-t_Z)^2+(u_X-u_Z)^2.
\tag{1}
$$
The differences on the right use the representatives of the block above.

If $t_Y=(t_X+t_Z)/2-1/2$, then $\Delta(t^2)=(t_X-t_Z)^2/2+2[(t_Y+1/2)^2-t_Y^2]\ge1/2$. If $t_Y=(t_X+t_Z)/2$ and the endpoints belong to different bands, their first coordinates differ by at least $\epsilon$, so $\Delta(t^2)\ge\epsilon^2/2$. In either case $\Delta F_\epsilon\ge 3-1=2$, since $\Delta G\ge-1/8$ and $\epsilon<1/2$. The right side of (1) is at most 2.

The remaining case has $t_Y=(t_X+t_Z)/2$ and both endpoints in the same band, so $Y$ belongs to that band too. In the low band, $w_X+w_Z-2w_Y$ is an integer in $(-1,1)$, hence zero. In the high band, the centers contribute $(\sigma_X+\sigma_Z-2\sigma_Y)/4$, a multiple of $1/2$, while the offsets contribute a number strictly between $-1/2$ and $1/2$. The congruence forces the offset contribution to vanish and the center contribution to be an integer. This implies $\sigma_X=\sigma_Z$. In both bands $w_X-w_Z=u_X-u_Z$ and
$$
\Delta F_\epsilon=3\epsilon^{-2}(t_X-t_Z)^2+4(u_X-u_Z)^2.
$$
This proves (1), including the case where $Y$ uses the high arc opposite that of both endpoints.

## 4. From a block to an integer bound

Choose $s=\sqrt{3/2}$, take $m$ copies of $T_\epsilon$, and set $\epsilon=\alpha/(m+1)$. The product has measure at least $(\alpha-\epsilon/2)^m\ge\alpha^m/2$. The sum $E$ of the block energies is bounded by $7m\epsilon^{-2}=O(m^3)$. Partition its range into intervals of length $\delta^2/3$, $0<\delta<1/4$, and take the largest slice $S$. Its measure is at least a positive absolute constant times $\alpha^m\delta^2/m^3$. If $X,Z,Y\in S$ satisfy $X+Z=2Y$, then (1) and the slice width give
$$
\lVert X-Z\rVert_{\mathbb T,\infty}<\delta ,
$$
where the norm is the maximum circular coordinate distance to zero.

Use the affine torus embedding from the second proof of Theorem 1.1 in Elsholtz et al. Set $\delta=N^{-1/(2m)}/4$ for $N\ge2$. For a uniform $b\in\mathbb T^{2m}$ and every nonzero integer $j$, $jb$ is uniform. The probability that any $1\le j<N$ has $\lVert jb\rVert_{\mathbb T,\infty}\le\delta$ is at most $(N-1)(2\delta)^{2m}<1$. Fix a $b$ that avoids all such returns. A uniform translation $a$ gives expected size $N\mu(S)$ for $\{n\in[1,N]:a+nb\in S\}$. Some translation attains at least that size. A nonconstant progression in this set would create a return with $j=|X_{\mathrm{int}}-Z_{\mathrm{int}}|\in[1,N-1]$, where $X_{\mathrm{int}}$ and $Z_{\mathrm{int}}$ are its integer endpoints. Hence
$$
r_3(N)\ \ge\ C_0\,N\,\alpha^m\,N^{-1/m}m^{-3}
$$
for an absolute $C_0>0$. Taking $m=\lceil\sqrt{\log N/\log(1/\alpha)}\rceil$ gives the claimed bound. [Elsholtz et al., affine embedding argument](https://arxiv.org/html/2406.12290v1#S3)

## Checks and limits

Run `python -B verify_paired_arcs.py` with Python 3.10 or later. The checker recovers the polygon areas, tests all three-cell combinations for an upward wrap in two rational instances, and checks (1) on 91,818 triples in even and odd torus grids. It uses exact Minkowski sums of polygon vertices, independently of the circular-distance proof. A widening that removes the rising edge admits the explicit torus triple
$$
X=(2/25,19/200),\qquad Y=(4/5,117/500),\qquad Z=(13/25,373/1000).
$$
For $s=6/5$ the original rising edge excludes $Z$.

## Lean replay

Lean verifies the exact area, the modular midpoint energy inequality, the passage to integer sets, the dimension choice, and the strict improvement over the published exponent. The final theorem is `PairedArcs.pairedArcs_asymptotic` in `TorusTransfer.lean`. For every integer $N$ with $\log N\ge1$, it produces a subset of $[1,N]$ with the displayed size bound and rules out progressions with distinct endpoints. Equal endpoints in the midpoint equation force all three terms to agree.

Run the replay from a Lake workspace with Lean 4.36.0 and Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. Give the script a build directory for the compiled module.

```powershell
lake env pwsh -NoProfile -File /path/to/erdos-142/replay_lean.ps1 -BuildDir /path/to/build
```

The axiom audit prints `propext`, `Classical.choice`, and `Quot.sound` for the final bound and its key lemmas.

The comparison is with the exact published expression from Elsholtz et al. A targeted literature review found no matching block. Independent review of the argument and the literature is still pending. The result gives a denser construction and a better lower bound for $k=3$.
