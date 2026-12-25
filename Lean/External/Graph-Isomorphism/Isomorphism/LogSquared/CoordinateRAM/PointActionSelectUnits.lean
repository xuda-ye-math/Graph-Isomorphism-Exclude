module

public import Isomorphism.LogSquared.CoordinateRAM.PointActionOldQuery

@[expose] public section

/-! # Bypass scalar factors before requesting any old quotient coordinates -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.LogSquared.Coordinates GI.LogSquared.Coordinates.Native
open GI.LogSquared.Classical.Twist.Data GI.FiniteAlgebra Module
open GI.Vector.Coordinates.Decompose.Effective GI.Vector.Affine
open scoped TensorProduct
attribute [local instance] Frame.FourthPower.spaceGroup Frame.FourthPower.spaceModule

namespace SampleChart
open GI.RAM.Quartic GI.LogSquared.Wide.Wire.RecoveryPlay
open GI.Vector.Source GI.RAM.First.Quartic.Inflation.Affine
open GI.FiniteAlgebra.ExtensionRows
open scoped _root_.Classical
variable {y : α → ChiefJob} (h : ChartData Γ y)
    (i : ∀ b, Index (y b)) (hi : Num Γ (fun b => (i b).val))



set_option maxHeartbeats 480000 in
theorem selectUnits (read : ReadsOldUnits) : ReadsUnits := by
  intro α Γ y h i hi a ha j k hj hk
  let P := fun b => IsLine (y b) (a b)
  let e := @Subtype.val α (fun b => ¬P b)
  have inc : Inclusion Γ (Γ.reindex e) e := ⟨id,fun _ _ => rfl⟩
  let digit := fun (v : ∀ b, DigitVector (y b) (i b)) (z : Subtype (fun b => ¬P b)) =>
    Tape.oldDigit (y (e z)).D (y (e z)).covers (y (e z)).main (i (e z))
      (v (e z)) (a (e z)) (not_not.mp z.property)
  have t := read _ (h.pull e inc) (fun z => i (e z)) (hi.reindex e)
    (fun z => a (e z)) (ha.weaken inc) (fun z => z.property)
    (digit j) (digit k) (hj.reindex e) (hk.reindex e)
  let A : ∀ b, Physical.ActiveEnd (y b).D (a b) :=
    fun b => if hb : P b then 1 else t.choose ⟨b,hb⟩
  refine ⟨A,?_,?_⟩
  · intro b
    constructor
    · intro hb
      exact dite_eq_left (show P b from hb)
    intro he
    have hb : ¬P b := not_not.mpr he
    have hh : A b = t.choose ⟨b,hb⟩ := dite_eq_right hb
    intro v
    exact (congrArg (fun T : Physical.ActiveEnd (y b).D (a b) =>
      Tape.oldProjection (y b).D (y b).covers (y b).main (i b) (a b) (T v)) hh).trans
      (t.choose_spec.1 ⟨b,hb⟩ v)
  unfold BlockTable Spectral.Table
  apply cases_word (P := P) (lineFlag h a ha)
  · let f := @Subtype.val α P
    have hf : Inclusion Γ (Γ.reindex f) f := ⟨id,fun _ _ => rfl⟩
    apply Word.congr (identityTable (h.pull f hf) (fun z => a (f z)))
    intro z
    dsimp only [A]
    rw [dite_eq_left z.property]
  apply Word.congr t.choose_spec.2
  intro z
  dsimp only [A]
  rw [dite_eq_right z.property]

end SampleChart

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
