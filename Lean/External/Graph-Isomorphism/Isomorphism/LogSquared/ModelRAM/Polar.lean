module

public import Isomorphism.LogSquared.ModelRAM.Pairing

@[expose] public section

/-! # Testing the radical of the polar form by exhaustive vector evaluation -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.ModelPlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open GI.RAM.Quartic
open GI.LogSquared.Models

variable {α : Type} {Γ : Formula.Context α}

open GI.RAM.First.Quartic.LabelScheme (bit_forall bit_exists)
variable {u : α → Format} {m : α → ℕ}
    {v w : ∀ i, Fin (m i) → (u i).K}
    {A B : ∀ i, Matrix (Fin (m i)) (Fin (m i)) (u i).K}

open GI.LogSquared.Classical.Twist.Data (tuples tuples_all)

def vectorsOf (u : α → Format) (m : α → ℕ) :=
  fun i => tuples (u i).table.rows (m i)

def rowCount (u : α → Format) (m : α → ℕ) :=
  fun i => (vectorsOf u m i).length

def vectorAt (u : α → Format) (m : α → ℕ) (z : Σ i, Fin (rowCount u m i)) :=
  (vectorsOf u m z.1).get z.2

theorem Space.vector (s : Space Γ u m) :
    Line (Γ.bindFin (rowCount u m)) (fun z => u z.1) (fun z => m z.1)
      (vectorAt u m) := s.rows.entries

theorem Space.all (s : Space Γ u m) {P : ∀ i, (Fin (m i) → (u i).K) → Prop}
    (t : Num (Γ.bindFin (rowCount u m)) (fun z => bit (P z.1 (vectorAt u m z)))) :
    Num Γ (fun i => bit (∀ x, P i x)) := by
  apply (bit_forall s.rows.count (q := fun i j => P i ((vectorsOf u m i).get j)) t).congr
  intro i
  apply congrArg bit
  apply propext
  refine ⟨fun h x => ?_,fun h j => h _⟩
  obtain ⟨j,rfl⟩ := List.mem_iff_get.mp (tuples_all (u i).table.all _ x)
  exact h j

theorem Grid.radical (h : Grid Γ u m A) (k : Line Γ u m v) (s : Space Γ u m) :
    Num Γ (fun i => bit (∀ y, Models.quadratic (A i) (v i + y) -
      Models.quadratic (A i) (v i) - Models.quadratic (A i) y = 0)) := by
  apply s.all
  let r := rowCount u m
  have d := s.lift r
  have a := h.lift r
  have b := k.lift r
  have t := (a.quadratic (b.add s.vector d) d).sub (a.quadratic b d) d.field
  exact (t.sub (a.quadratic s.vector d) d.field).eq d.field.null d.field

theorem Grid.polar (h : Grid Γ u m A) (s : Space Γ u m) :
    Num Γ (fun i => bit (Models.polarTest (u i).table.rows (A i) = true)) := by
  suffices w : Num Γ (fun i => bit (∀ x, (∀ y, Models.quadratic (A i) (x+y) -
      Models.quadratic (A i) x - Models.quadratic (A i) y = 0) → x = 0)) by
    apply w.congr
    intro i
    rw [Models.polarTest_iff (u i).table.all,Models.polar_iff]
  apply s.all
  let r := rowCount u m
  have d := s.lift r
  have k := (h.lift r).radical s.vector d
  apply (bit_not (bit_and k (bit_not (s.vector.eq d.zero d)))).congr
  intro i
  simp only [not_and,not_not]

end GI.LogSquared.Wide.Wire.ModelPlay
end
