# The length law of the four-leaf tree with two adjacent internal vertices

## Original statement

Let $T$ consist of two adjacent internal vertices, each joined to two leaves, with all five edges of length one. Then $L_T=\tfrac13\,\delta_{(2,4,5)}+\tfrac23\,\delta_{(3,4,5)}$: the record $(W_2,W_3,W_4)$ equals $(2,4,5)$ with probability $\tfrac13$ and $(3,4,5)$ with probability $\tfrac23$.

## Source or original work

Fangyuan Lin, What random subtree lengths reveal about trees, arXiv version 1, Section 1.1, Example 1.1.

## Definitions and assumptions

$\delta_w$ is the point mass at the record $w$. $W_k$ is the total length of the smallest subtree containing the first $k$ leaves of a uniformly random order of the four leaves.

[Portal preparation and Lean input](lean/preparation/portal-publication/README.md)

## Original paper

Section 1 opening and Section 1.1, the problem setting and Question 1.2

https://arxiv.org/pdf/2612.02091v1

Paper 6b29e964c2d5ca259e1da989 / 6 / s1-1

SHA-256: 03e4d8690a055c46b01784e97ad68a369a3f4f210f72d162da3ef2418eaf8396

Page 3, Section 1.1, Example 1.1

Example 1.1 (A four-leaf example). Take two adjacent internal vertices (i.e. joined by one edge) and attach two leaves to each. Give all five edges length one (Fig. 1). Of the (4 choose 2) = 6 possible initial pairs, two share a neighbour and have distance two; the other four have distance three. Every three-leaf set spans four edges, and all four leaves span five. Therefore L_T = (1/3) δ_(2,4,5) + (2/3) δ_(3,4,5), where δ_w is a point mass at the record w.
