# Circumference, truncation and Hamiltonian cycles in vertex-transitive graphs

All graphs are finite, simple and undirected. Write $n=|V(G)|$ except in the parameters of $GP(n,k)$. The circumference
$c(G)$ is the maximum number of vertices on a simple cycle, or zero if there is
none. A cycle has at least three vertices. Write $p(G)$ for the maximum number
of vertices on a nonempty simple path, with maximum zero if no such path exists.
A Hamiltonian graph has a spanning simple cycle. A traceable graph has a
spanning simple path. All numerical parameters below are natural numbers.

## Theorem 1. Circumference and integer bounds

For every connected vertex-transitive graph $G$ on $n\ge 3$ vertices,
$$
3c(G)^5\ge 5n^3 \qquad\text{and}\qquad c(G)\ge B_{\rm new}(n).
$$

Set $s(3)=9$, $s(4)=18$ and $s(k)=k(k+1)$ for $k\ge 5$. The two bounds
compared with Babai's $B_{\rm Babai}(n)=\min(n,\lceil\sqrt{3n}\rceil)$ are
$$
\begin{aligned}
B_{\rm new}(n)
 &=\min\left(n,\min_{3\le k\le n+3}
 \max\left\{\lceil\sqrt{kn}\rceil,\left\lceil\frac{2n}{s(k)}\right\rceil\right\}\right),\\
B_{\rm DeVos}(n)
 &=\min\left(n,\min_{3\le k\le n+3}
 \max\left\{\lceil\sqrt{kn}\rceil,\left\lceil\frac{n}{k(k+1)}\right\rceil\right\}\right).
\end{aligned}
$$
For $n\ge 3$, larger $k$ give $\sqrt{kn}>n$ and cannot lower either minimum.

* $B_{\rm new}$ equals $B_{\rm Babai}$ for $3\le n\le 63$. At $64$ their
  values are $15$ and $14$, respectively.
* $B_{\rm DeVos}$ equals $B_{\rm Babai}$ for $3\le n\le 444$. Both equal
  $37$ at $444$. At $445$ their values are $38$ and $37$, respectively.
* For $k\ge 3$, $n,t\ge 1$, $kn\le t^2$ and $2n\le s(k)t$,
  $3t^5=5n^3$ holds exactly when $(k,n,t)=(5,1125,75)$.
  In particular, $B_{\rm new}(1125)=75$. This equality concerns the numerical
  bounds and makes no assertion that a graph realizes the triple.

The supporting results use the following hypotheses.

* For vertex subsets $A,B$, if every set meeting every simple path from $A$
  to $B$ has size at least $k$, there are $k$ pairwise vertex-disjoint such
  paths. A single vertex of $A\cap B$ counts as a path.
* In a nonempty vertex-transitive graph, if $|A\cap\sigma(B)|\ge r$ for
  every automorphism $\sigma$, then $|A||B|\ge rn$.
* A connected vertex-transitive graph in which every vertex has degree at
  least three is 3-vertex-connected. This means it has more than three
  vertices and remains connected after deletion of fewer than three vertices.
* In a 3-vertex-connected graph, two longest cycles with distinct vertex sets
  share at least three vertices. If a pair minimizes the intersection size
  $k$ among all such pairs, some set of at most $s(k)$ vertices meets every
  longest cycle in at least two vertices.

## Theorem 2. Cubic triangle truncation

The vertices of the clique replacement $K(G)$ are the directed edges of $G$.
Two distinct directed edges are adjacent in $K(G)$ exactly when they have the
same initial vertex or are reverses of each other. For cubic $G$, write
$T(G)=K(G)$.

For every nonempty cubic graph $G$, including disconnected graphs,
$$
c(T(G))=3c(G) \qquad\text{and}\qquad p(T(G))=3p(G).
$$
Thus $T(G)$ is Hamiltonian exactly when $G$ is Hamiltonian, and $T(G)$ is
traceable exactly when $G$ is traceable.

The Petersen graph $P=GP(5,2)$ and the Coxeter graph $X$ are connected,
cubic and vertex-transitive. Petersen has girth five. Each graph in the
table is traceable and has no Hamiltonian cycle.

| Graph | Order | Circumference | Longest path order |
|---|---:|---:|---:|
| $P$ | 10 | 9 | 10 |
| $T(P)$ | 30 | 27 | 30 |
| $X$ | 28 | 27 | 28 |
| $T(X)$ | 84 | 81 | 84 |

## Theorem 3. Hamiltonicity and symmetry of clique replacements

For a $d$-regular graph $G$ with $d\ge 3$ and $n\ge 2$, $K(G)$ is Hamiltonian
if and only if $G$ is supereulerian, meaning it has a connected spanning
subgraph with all degrees even. Each of the following conditions suffices
for $K(G)$ to be Hamiltonian.

* $G$ is connected and $2m$-regular with $m\ge 2$.
* $G$ is connected, vertex-transitive and $d$-regular with $d\ge 4$.

In a connected vertex-transitive $d$-regular graph every nonempty proper
vertex subset has at least $d$ edges to its complement. In any nonempty
graph where all such cuts have at least four edges there are two
edge-disjoint spanning trees. Any graph with two edge-disjoint spanning
trees is supereulerian.

Whenever every vertex of $G$ has degree at least three,
$\operatorname{Aut}(K(G))\cong\operatorname{Aut}(G)$ and $K(G)$ is
vertex-transitive if and only if $G$ is arc-transitive.

| Graph | Properties of the base graph | Order of $K(G)$ | Is $K(G)$ Hamiltonian? |
|---|---|---:|---|
| `B14` | 5-regular, not supereulerian | 70 | No |
| `G17` | Connected, 4-regular, non-Hamiltonian, circumference 12 | 68 | Yes |
| `G26` | Connected, 5-regular, non-traceable, supereulerian | 130 | Yes |

## Theorem 4. Non-Cayley graphs, generalized Petersen graphs and cycle counts

None of $P,T(P),X,T(X)$ admits a subgroup of its automorphism group acting
freely and transitively on its vertices. All four graphs are nonempty, so
this rules out a Cayley representation in each case.

* No order-10 subgroup of $S_5$ acts freely on the two-element subsets of a
  five-element set. There is no order-30 subgroup of $S_5$.
* A group of order 336 in which every Sylow 7-subgroup has normalizer of
  order 42 has no subgroup of order 28 or 84. The automorphism group of
  $X$ has order 336 and satisfies this normalizer condition.

The generalized Petersen graph $GP(n,k)$ on $2n$ vertices is cubic for
$n\ge 3$, $1\le k$ and $2k<n$. For every $m\ge 0$, put $n=6m+5$. Then
$n\ne 10$ and $GP(n,2)\cong GP(n,3m+2)$. For each of $k=2$ and $k=3m+2$,
the congruence $k^2\equiv\pm1\pmod n$ holds exactly when $m=0$.
The paper combines these results with the classifications of Alspach and
Frucht–Graver–Watkins to identify Petersen as the only non-Hamiltonian
vertex-transitive cubic generalized Petersen graph up to isomorphism.
The Lean statements cover cubicity, the isomorphism and the arithmetic.
The classifications themselves remain outside Lean.

The line graph $L(P)$ is connected, vertex-transitive and 4-regular on
15 vertices. Every pair of distinct vertices occurs as the endpoints of a
spanning simple path. There are exactly 160 Hamiltonian cycles counted by
their undirected edge sets, so changes of starting point or orientation do
not change the count.

### External census in Theorem 4

The paper's enumeration up to isomorphism for $1\le n\le 15$ gives 269
vertex-transitive graphs, of which 229 are connected, 263 are Cayley and
six are non-Cayley. Among connected vertex-transitive graphs of orders
$3\le n\le 15$, Petersen is the only exception to Hamiltonicity. Among
these connected vertex-transitive graphs of degree at least three, Petersen
is the only non-bipartite exception to Hamilton-connectedness. Each bipartite
graph in the same class has a spanning path between any two vertices in
opposite parts.

Among the 43 connected vertex-transitive graphs of order 15 and degree at
least three, $L(P)$ uniquely minimizes the number of undirected Hamiltonian
cycles. The next count is 325. All 36 graphs in this class of degree at
least six have at least 115,185 such cycles. The enumeration and these
comparisons remain outside Lean because of the scale of the computation.
The exact count for $L(P)$ is a separate Lean theorem.
