module

public import GIE.Example.Book

@[expose] public section

/-! # Permuting the two endpoints and the four paths -/

noncomputable section
namespace GIE.Example

open Equiv SimpleGraph

variable {r s : ℕ}

abbrev Moves (r s : ℕ) :=
  {q : Perm EndPoint × Perm Page // ∀ i, q.1 (color r i) = color s (q.2 i)}

def push (q : Perm EndPoint × Perm Page) : Perm Vertex :=
  sumCongr q.1 (prodCongr q.2 (.refl Role))

theorem push_inj : Function.Injective push := by
  intro a b e
  apply Prod.ext
  · exact Perm.ext fun x => Sum.inl.inj (congrArg (fun f : Perm Vertex => f (.inl x)) e)
  · exact Perm.ext fun i => (Prod.mk.inj (Sum.inr.inj
      (show Sum.inr (a.2 i,(0 : Role)) = (Sum.inr (b.2 i,0) : Vertex) from
        congrArg (fun f : Perm Vertex => f (.inr (i,0))) e))).1

def make (q : Moves r s) : book r ≃g book s where
  toEquiv := push q.val
  map_rel_iff' := by
    rintro (a|⟨i,k⟩) (d|⟨j,m⟩)
    · exact not_congr q.val.1.injective.eq_iff
    · change meets s (q.val.1 a) (q.val.2 j,m) ↔ meets r a (j,m)
      simp [meets,← q.property,q.val.1.injective.eq_iff]
    · change meets s (q.val.1 d) (q.val.2 i,k) ↔ meets r d (i,k)
      simp [meets,← q.property,q.val.1.injective.eq_iff]
    · exact and_congr_left' q.val.2.injective.eq_iff

theorem make_inj : Function.Injective (make (r := r) (s := s)) := by
  intro x y h
  exact Subtype.ext (push_inj (congrArg RelIso.toEquiv h))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
theorem number : Fintype.card (Moves 3 1) = 6 ∧ Fintype.card (Moves 3 2) = 0 ∧
    Fintype.card (Moves 3 3) = 6 ∧ Fintype.card (Moves 2 2) = 8 := by decide +kernel

end GIE.Example
