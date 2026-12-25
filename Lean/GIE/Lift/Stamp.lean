module

public import GIE.Lift.Refinement
public import GIE.Closure.Histogram

@[expose] public section

/-! # Marked seeds and equivariant Boolean matrices -/

noncomputable section
namespace GIE.Lift

open GI GI.FiniteAlgebra.Transport Equiv
open GIE.Transport GIE.Occurrences GIE.Records GIE.Records.Weighted

variable {n m k t : ℕ}
open GIE.Closure

def stamp (P : Fin k → Fin n → Prop) : Columns.Name (k*n) := by
  classical
  exact Finset.univ.filter (fun j => P j.divNat j.modNat)

theorem at_cell (P : Fin k → Fin n → Prop) (r : Fin k) (x : Fin n) :
    finProdFinEquiv (r,x) ∈ stamp P ↔ P r x := by
  classical
  have h := finProdFinEquiv.symm_apply_apply (r,x)
  simp only [stamp,Finset.mem_filter,Finset.mem_univ,true_and]
  exact iff_of_eq (congrArg (fun a => P a.1 a.2) h)

theorem cell_equal {P Q : Fin k → Fin n → Prop} (e : stamp P = stamp Q) (r : Fin k) (x : Fin n) :
    P r x ↔ Q r x := by rw [← at_cell P r x,← at_cell Q r x,e]

theorem stamp_map {P Q : Fin k → Fin n → Prop} {w : Maps n}
    (h : ∀ r y, P r (w y) ↔ Q r y) : stamp P = push (Tuples.expand k w) (stamp Q) := by
  ext j
  obtain ⟨⟨r,x⟩,rfl⟩ := finProdFinEquiv.surjective j
  obtain ⟨y,rfl⟩ := w.surjective x
  rw [pushed,at_cell,← Tuples.expand_apply w r y]
  simpa [at_cell] using (h r y)

structure Scene (n : ℕ) where
  color : Fin n → Bits
  seed : Fin n → Prop
  arc : Fin n → Fin n → Bits

namespace Scene

variable {A B : Scene n} {p w : Maps n}

/-- Every candidate and every actual map goes from the second scene to the first. -/
structure Matches (A B : Scene n) (p : Maps n) : Prop where
  color : ∀ x, B.color x = A.color (p x)
  seed : ∀ x, B.seed x ↔ A.seed (p x)
  arc : ∀ x y, B.arc x y = A.arc (p x) (p y)

def mark (A : Scene n) (x : Fin n) : Label (1*n) :=
  (stamp (fun _ y => A.seed x ∧ x = y),A.color x)

theorem mark_equal {x y : Fin n} (e : A.mark x = A.mark y) :
    start A.color A.seed x y := by
  refine ⟨congrArg Prod.snd e,?_⟩
  by_cases z : x = y
  · exact .inl z
  have r := cell_equal (P := fun _ y => A.seed x ∧ x = y)
    (Q := fun _ w => A.seed y ∧ y = w) (congrArg Prod.fst e) 0
  exact .inr ⟨fun h => z ((r x).mp ⟨h,rfl⟩).2.symm,fun h => z ((r y).mpr ⟨h,rfl⟩).2⟩

theorem Matches.initial (h : Matches A B p) (a : ∀ i, B.seed i → w i = p i) (x : Fin n) :
    A.mark (p x) = act 1 w (B.mark x) := by
  refine Prod.ext (stamp_map (P := fun _ y => A.seed (p x) ∧ p x = y)
    (Q := fun _ y => B.seed x ∧ x = y) (w := w) ?_) (h.color x).symm
  intro r y
  rw [← h.seed]
  exact and_congr_right fun u => by rw [← a _ u,w.injective.eq_iff]

end Scene

end GIE.Lift
