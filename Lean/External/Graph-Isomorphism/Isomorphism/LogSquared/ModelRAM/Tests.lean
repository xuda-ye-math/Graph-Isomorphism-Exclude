module

public import Isomorphism.LogSquared.ModelRAM.Product

@[expose] public section

/-! # Identity, unitary and isometry tests on numbered matrices -/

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

open GI.RAM.First.Quartic.LabelScheme (bit_eq_num)

theorem Space.identity (s : Space Γ u m) : Grid Γ u m (fun _ => 1) := by
  apply grid s.dim
  apply line (s.dim.liftFin m)
  let n := fun z : Σ i, Fin (m i) => m z.1
  have f := (s.field.lift m).lift n
  apply Word.congr (Word.iteEq ((Num.finIndex Γ m).liftFin n) (Num.finIndex _ n)
    f.unit f.null)
  intro z
  simp only [Matrix.one_apply,Fin.ext_iff]
  split <;> rfl

theorem Grid.unitary {q : α → ℕ} (h : Grid Γ u m A) (s : Space Γ u m)
    (pos : ∀ i, 0 < m i) (hq : Num Γ q) :
    Num Γ (fun i => bit ((A i).det = 1 ∧ ((A i).map (· ^ q i)).transpose * A i = 1)) :=
  bit_and ((h.det s pos).eq s.field.unit s.field)
    ((((h.frobenius s hq).transpose s).mul h s).eq s.identity s)

theorem Grid.preserves (h : Grid Γ u m A) (k : Grid Γ u m B) (s : Space Γ u m) :
    Num Γ (fun i => bit (∀ x, Models.quadratic (A i) (Matrix.mulVec (B i) x) =
      Models.quadratic (A i) x)) := by
  apply s.all
  let r := rowCount u m
  have d := s.lift r
  have a := h.lift r
  exact (a.quadratic ((k.lift r).mulVec s.vector d) d).eq (a.quadratic s.vector d) d.field

end GI.LogSquared.Wide.Wire.ModelPlay
end
