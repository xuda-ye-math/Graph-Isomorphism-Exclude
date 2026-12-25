module

public import GITheory.Position.Batches.Branch
public import GIReduce.Position.Batches.Candidates
public import GIReduce.Position.Batches.Align

@[expose] public section

/-!
# Joining independent product answers to the actual group

For an aligned branch we allow either one answer for each eligible
batch element or a single product coset. An unsuccessful alignment
requires no intersections. The proof keeps the actual group separate
from the ambient wreath action and the chosen complement subgroup.
-/

namespace GI.Position.Batches.Family

open GI.FiniteAlgebra GI.FiniteAlgebra.Transport WreathAction Coupling Module

universe v

variable {F H V C L T : Type*} [Field F] [Group H] [AddCommGroup V] [Module F V]
  [Ring C] [Algebra F C] [Module Cᵐᵒᵖ V] [IsScalarTower F Cᵐᵒᵖ V] [Group L] [Group T]
  {G X : Type v} [Group G] [DecidableEq X] {w : H →* Wreath G X}
  {D : Context F H V C} {t : ℕ} {d : Cˣ} (A : Family D w t)
  (x y : V) (E : A.Choices x) (η : L →* H) (r : H → L)
  {B B' : Finset X} (ψ : T →* A.Y B) (q : GeneratorCoset L)
  (m₀ : withinBatch w B)
  (hz : (A.space x B).map (D.move (m₀.val * η q.rep) d).toLinearMap = A.space y B')
  (service : ∀ p : Pair H, p.Reply)
  (hr : Function.LeftInverse r η) (hb : B ∈ A.batches) (h : A.Split η ψ q B')

section Elements

variable (gs : List (A.Eligible x B)) (a : A.Eligible x B → Option (GeneratorCoset T))

def joinElements : Query (Pair.Reply (H := H)) (Option (GeneratorCoset L)) :=
  Coupling.join η r q (byElements (A.Eligible x B).subtype (A.combined ψ)
    (m₀.val * η q.rep) gs a)

include hr hb h in
theorem joinElements_correct (hg : ∀ g, g ∈ gs)
    (ha : ∀ g v, v ∈ answers (a g) ↔ A.success x y E η ψ q m₀ hz g v) :
    answers ((A.joinElements x η r ψ q m₀ gs a).run service) =
      q.solutions ∩ A.cell x y E η B B' := by
  apply join_correct _ _ _ _ _ hr _ (A.cell_ternary x y E η B B')
  intro l hl
  exact (byElements_iff _ _ _ _ _ hg _ ha _).trans (A.branch_iff x y E η ψ q m₀ hz hb h l hl).symm

omit [DecidableEq X] in
theorem joinElements_count :
    ((A.joinElements x η r ψ q m₀ gs a).requests service).length ≤ gs.length := by
  rw [joinElements,join_requests,List.length_map]
  exact byElements_length _ _ _ _ _

end Elements

section Product

variable [Fintype X] (hw : Function.Injective w) (hy : A.Y B ≤ (slots w).lock B)
    (b : Option (GeneratorCoset (A.Eligible x B × T)))

def joinProduct : Query (Pair.Reply (H := H)) (Option (GeneratorCoset L)) :=
  Coupling.join η r q (byProduct (A.Eligible x B).subtype (A.combined ψ)
    (m₀.val * η q.rep) (A.combined_commute x ψ hw hy) b)

include hr hb h in
theorem joinProduct_correct
    (ha : ∀ g v, (g,v) ∈ answers b ↔ A.success x y E η ψ q m₀ hz g v) :
    answers ((A.joinProduct x η r ψ q m₀ hw hy b).run service) =
      q.solutions ∩ A.cell x y E η B B' := by
  apply join_correct _ _ _ _ _ hr _ (A.cell_ternary x y E η B B')
  intro l hl
  exact (byProduct_iff _ _ _ _ _ _ ha _).trans (A.branch_iff x y E η ψ q m₀ hz hb h l hl).symm

theorem joinProduct_count :
    ((A.joinProduct x η r ψ q m₀ hw hy b).requests service).length ≤ 1 := by
  rw [joinProduct,join_requests,List.length_map]
  exact byProduct_length _ _ _ _ _

end Product

include h in
theorem scan_failure [DecidableEq F] {p k m n : ℕ} [Fact p.Prime] [Algebra (ZMod p) F]
    (e : Basis (Fin k) (ZMod p) F) (a : Basis (Fin m) F C) (b : Basis (Fin n) F V)
    (rs ts : List V) (ms : List (withinBatch w B)) (hm : ∀ l, l ∈ ms)
    (hr : rowSpan F rs = A.space x B) (ht : rowSpan F ts = A.space y B')
    (hn : D.firstAlignment e a b rs ts ms (η q.rep) = none) :
    q.solutions ∩ A.cell x y E η B B' = ∅ := by
  apply A.no_alignment x y E η ψ q h
  intro l he
  rw [← hr, ← ht, ← D.correction_iff e a b] at he
  have hu := Option.map_eq_none_iff.mp (List.findSome?_eq_none_iff.mp hn l (hm l))
  rw [hu] at he
  exact Bool.false_ne_true he

end GI.Position.Batches.Family
