import Target

abbrev Vertex := Fin 6

def edges : Finset (Sym2 Vertex) := {s(0, 1), s(0, 2), s(0, 3), s(1, 4), s(1, 5)}

instance : DecidableRel exampleTree.Adj := fun a b =>
  decidable_of_iff (s(a, b) ∈ edges ∧ a ≠ b) (by simp [exampleTree, edges])

instance (e : Sym2 Vertex) : DecidableRel (exampleTree.deleteEdges {e}).Adj := fun a b =>
  inferInstanceAs (Decidable (exampleTree.Adj a b ∧ ¬ (s(a, b) = e ∧ a ≠ b)))

def leaves : Finset Vertex := {2, 3, 4, 5}

theorem leafSet_eq : leafSet exampleTree = leaves := by
  apply Finset.ext
  intro v
  rw [leafSet, Finset.mem_filter, ← Set.fintypeCard_eq_ncard,
    SimpleGraph.card_neighborSet_eq_degree, SimpleGraph.degree, SimpleGraph.neighborFinset_eq_filter]
  fin_cases v <;> decide +kernel

theorem exampleEdges : ∀ e : Sym2 Vertex, e ∈ exampleTree.edgeSet ↔ e ∈ edges := by
  intro e
  obtain ⟨a, b⟩ := e
  change exampleTree.Adj a b ↔ s(a, b) ∈ edges
  fin_cases a <;> fin_cases b <;> decide +kernel

def side (e : Sym2 Vertex) (v : Vertex) : Bool :=
  if e == s(0, 1) then v == 1 || v == 4 || v == 5
  else if e == s(0, 2) then v == 2
  else if e == s(0, 3) then v == 3
  else if e == s(1, 4) then v == 4
  else v == 5

theorem reachable_iff_side : ∀ e ∈ edges, ∀ a b : Vertex,
    (exampleTree.deleteEdges {e}).Reachable a b ↔ side e a = side e b := by
  decide +kernel

def spanCode (A : Finset Vertex) : ℕ :=
  (edges.filter fun e =>
    ∃ a ∈ A, ∃ b ∈ A, side e a ≠ side e b).card

theorem spanLength_eq (A : Finset Vertex) : spanLength exampleTree (fun _ => 1) A =
    (spanCode A : ℝ) := by
  unfold spanLength spanCode
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
  congr 2
  apply Finset.ext
  intro e
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, exampleEdges]
  exact and_congr_right fun h => by simp only [reachable_iff_side e h]

def recordCode {n : ℕ} (f : Fin n → Vertex) : List ℕ :=
  List.ofFn fun i : Fin (n - 1) =>
    spanCode ((Finset.univ.filter fun j : Fin n => j.val < i.val + 2).image f)

theorem lengthRecord_eq {n : ℕ} (f : Fin n → Vertex) :
    lengthRecord exampleTree (fun _ => 1) f = (recordCode f).map (fun n : ℕ => (n : ℝ)) := by
  rw [recordCode, List.map_ofFn, lengthRecord]
  congr 1
  funext i
  exact spanLength_eq _

def listings : Finset (Fin 4 → Vertex) :=
  Finset.univ.filter fun f => Function.Injective f ∧ ∀ i, f i ∈ leaves


theorem listings_count : listings.card = 24 := by decide +kernel

theorem record_cases : ∀ f ∈ listings,
    recordCode f = [2, 4, 5] ∨ recordCode f = [3, 4, 5] := by decide +kernel

theorem first_count : (listings.filter fun f => recordCode f = [2, 4, 5]).card = 8 := by
  decide +kernel

theorem second_count : (listings.filter fun f => recordCode f = [3, 4, 5]).card = 16 := by
  decide +kernel

theorem actual_count (code : List ℕ) :
    (listings.filter fun f =>
      lengthRecord exampleTree (fun _ => 1) f = code.map (fun n : ℕ => (n : ℝ))).card =
    (listings.filter fun f => recordCode f = code).card := by
  classical
  apply congrArg Finset.card
  apply Finset.ext
  intro f
  have injective : Function.Injective (List.map fun n : ℕ => (n : ℝ)) :=
    List.map_injective_iff.mpr Nat.cast_injective
  simp only [Finset.mem_filter, lengthRecord_eq, injective.eq_iff]

theorem wishpool_solution : wishpool_target_prop := by
  classical
  intro x
  unfold lengthLaw leafListings
  generalize h : leafSet exampleTree = L
  rw [leafSet_eq] at h
  subst L
  let ls : Finset (Fin 4 → Vertex) := Finset.univ.filter fun f =>
    Function.Injective f ∧ ∀ i, f i ∈ leaves
  have ls_eq : ls = listings := by
    apply Finset.ext
    intro f
    simp only [ls, listings, Finset.mem_filter]
  change (((ls.filter fun f => lengthRecord exampleTree (fun _ => 1) f = x).card : ℝ) /
    ls.card) = _
  rw [ls_eq, listings_count]
  by_cases first : x = ([2, 4, 5] : List ℝ)
  · subst x
    have count : (listings.filter fun f =>
        lengthRecord exampleTree (fun _ => 1) f = [2, 4, 5]).card = 8 := by
      simpa using (actual_count [2, 4, 5]).trans first_count
    rw [count]
    norm_num
  · by_cases second : x = ([3, 4, 5] : List ℝ)
    · subst x
      have count : (listings.filter fun f =>
          lengthRecord exampleTree (fun _ => 1) f = [3, 4, 5]).card = 16 := by
        simpa using (actual_count [3, 4, 5]).trans second_count
      rw [count]
      norm_num
    · have noMatch : (listings.filter fun f =>
          lengthRecord exampleTree (fun _ => 1) f = x) = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro f hf
        obtain ⟨listed, equal⟩ := Finset.mem_filter.mp hf
        rw [lengthRecord_eq] at equal
        rcases record_cases f listed with h₂ | h₃
        · rw [h₂] at equal
          exact first (by simpa using equal.symm)
        · rw [h₃] at equal
          exact second (by simpa using equal.symm)
      rw [noMatch]
      simp [first, second]
