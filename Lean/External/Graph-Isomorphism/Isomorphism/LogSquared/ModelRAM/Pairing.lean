module

public import Isomorphism.LogSquared.ModelRAM.Grid

@[expose] public section

/-! # Computing a quadratic value without dividing by two -/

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

theorem line (hm : Num Γ m) (h : Scalar (Γ.bindFin m) (fun z => u z.1)
    (fun z => v z.1 z.2)) : Line Γ u m v :=
  write_row (f := fun i => (u i).pack) (v := v) hm h

theorem grid (hm : Num Γ m)
    (h : Line (Γ.bindFin m) (fun z => u z.1) (fun z => m z.1)
      (fun z => A z.1 z.2)) : Grid Γ u m A :=
  write_row (f := fun i => packRow (m := m i) (u i).pack) (v := fun i j => A i j) hm h

theorem Space.zero (s : Space Γ u m) : Line Γ u m (fun _ => 0) :=
  line s.dim (s.field.lift m).null

theorem Line.add (h : Line Γ u m v) (k : Line Γ u m w) (s : Space Γ u m) :
    Line Γ u m (fun i => v i + w i) :=
  line s.dim (h.entries.add k.entries (s.field.lift m))

theorem Line.eq (h : Line Γ u m v) (k : Line Γ u m w) (s : Space Γ u m) :
    Num Γ (fun i => bit (v i = w i)) := by
  apply (bit_forall s.dim (q := fun i j => v i j = w i j)
    (h.entries.eq k.entries (s.field.lift m))).congr
  intro i
  exact congrArg bit (propext funext_iff.symm)

theorem Line.dot (h : Line Γ u m v) (k : Line Γ u m w) (s : Space Γ u m) :
    Scalar Γ u (fun i => dotProduct (v i) (w i)) :=
  Scalar.sum s.field s.dim (fun i j => v i j * w i j)
    (h.entries.mul k.entries (s.field.lift m))

theorem Grid.mulVec (h : Grid Γ u m A) (k : Line Γ u m v) (s : Space Γ u m) :
    Line Γ u m (fun i => Matrix.mulVec (A i) (v i)) :=
  line s.dim (h.rows.dot (k.lift m) (s.lift m))

theorem Grid.quadratic (h : Grid Γ u m A) (k : Line Γ u m v) (s : Space Γ u m) :
    Scalar Γ u (fun i => Models.quadratic (A i) (v i)) :=
  (k.dot (h.mulVec k s) s).congr fun _ => (Models.quadratic_apply ..).symm

end GI.LogSquared.Wide.Wire.ModelPlay
end
