import Mathlib

open Classical

/-- The leaves of a graph on `Fin m`: the vertices with exactly one neighbour. -/
noncomputable def leafSet {m : ℕ} (G : SimpleGraph (Fin m)) : Finset (Fin m) :=
  Finset.univ.filter fun v => (G.neighborSet v).ncard = 1

/-- The span length of a vertex set `A`: the total length of the edges `e` of `G` such that
`A` meets both components of `G` with `e` deleted, that is, the length of the smallest
subtree containing `A`. It is zero when `A` has at most one vertex. -/
noncomputable def spanLength {m : ℕ} (G : SimpleGraph (Fin m)) (len : Sym2 (Fin m) → ℝ)
    (A : Finset (Fin m)) : ℝ :=
  ∑ e ∈ Finset.univ.filter (fun e : Sym2 (Fin m) =>
      e ∈ G.edgeSet ∧ ∃ a ∈ A, ∃ b ∈ A, ¬ (G.deleteEdges {e}).Reachable a b), len e

/-- `W k` for a listing `f` of the leaves: the span length of the first `k` listed leaves. -/
noncomputable def spanAfter {m n : ℕ} (G : SimpleGraph (Fin m)) (len : Sym2 (Fin m) → ℝ)
    (f : Fin n → Fin m) (k : ℕ) : ℝ :=
  spanLength G len ((Finset.univ.filter fun i : Fin n => i.val < k).image f)

/-- The record `(W 2, ..., W n)` of a listing `f` of the `n` leaves, as a list of length `n - 1`. -/
noncomputable def lengthRecord {m n : ℕ} (G : SimpleGraph (Fin m)) (len : Sym2 (Fin m) → ℝ)
    (f : Fin n → Fin m) : List ℝ :=
  List.ofFn fun j : Fin (n - 1) => spanAfter G len f (j.val + 2)

/-- The listings of the leaves in some order: the injective maps from `Fin n` to the leaves,
where `n` is the number of leaves. -/
noncomputable def leafListings {m : ℕ} (G : SimpleGraph (Fin m)) :
    Finset (Fin (leafSet G).card → Fin m) :=
  Finset.univ.filter fun f => Function.Injective f ∧ ∀ i, f i ∈ leafSet G

/-- The length law: the probability that a uniformly random listing of the leaves produces
the record `x`. This is the joint distribution of `(W 2, ..., W n)`. -/
noncomputable def lengthLaw {m : ℕ} (G : SimpleGraph (Fin m)) (len : Sym2 (Fin m) → ℝ)
    (x : List ℝ) : ℝ :=
  (((leafListings G).filter fun f => lengthRecord G len f = x).card : ℝ) /
    ((leafListings G).card : ℝ)

/-- The tree of Example 1.1: the internal vertices `0` and `1` are joined by an edge, the
leaves `2` and `3` hang from `0`, and the leaves `4` and `5` hang from `1`. -/
def exampleTree : SimpleGraph (Fin 6) :=
  SimpleGraph.fromEdgeSet {s(0, 1), s(0, 2), s(0, 3), s(1, 4), s(1, 5)}

/-- Example 1.1: with all five edges of length one, the length law of the four-leaf tree puts
probability one third on the record `(2, 4, 5)` and two thirds on `(3, 4, 5)`. -/
def wishpool_target_prop : Prop :=
  ∀ x : List ℝ, lengthLaw exampleTree (fun _ => 1) x =
    if x = [2, 4, 5] then 1 / 3 else if x = [3, 4, 5] then 2 / 3 else 0
