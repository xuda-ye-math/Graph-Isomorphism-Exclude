module

public import GIReduce.Auxiliary.SingleExponential.Layers.Tower
public import GIReduce.Auxiliary.Radical.Obstruction
public import GITheory.Auxiliary.Common.Window

@[expose] public section

/-!
# Translating a matched obstruction back to the original target

A genuine pair becomes a motion only after removing the two
identity lifts. The obstruction is fixed by the image of that
motion. Putting back the left lift specifies the required image
of the obstruction for every genuine pair.
-/

noncomputable section
set_option autoImplicit false
namespace GI.Auxiliary.SingleExponential.Layers

open Module GI.FiniteAlgebra GI.Auxiliary.Residue GI.Auxiliary.Radical
open GI.Auxiliary.Common.Window

variable {F M G H : Type*} [Field F] [Ring M] [Algebra F M] [Group G] [Group H]
    {E : Family F G M} {B : Family F H M} {u : Mˣ} {i n : ℕ} [Finite M]

theorem barrier (z : E.Origin B u (layer E B i).before)
    (o : Obstruction.IdealRows (layer E B i).base n) {a : G × H} {p b : Mˣ}
    (hp : E.allows a.1 p) (hb : B.allows a.2 b) (he : p = b*u) :
    move (rowSpan F o.list) (Units.map (bar F).toMonoidHom p) =
      move (rowSpan F o.list) (Units.map (bar F).toMonoidHom z.left) := by
  let L := layer E B i
  let t : L.Target := ⟨z.target,z.normalized⟩
  have hl : E.allows a.1 (p*z.left⁻¹) :=
    (E.right z.first).mp (by rwa [inv_mul_cancel_right])
  have hr : B.allows a.2 (b*z.right⁻¹) :=
    (B.right z.second).mp (by rwa [inv_mul_cancel_right])
  have eq : p*z.left⁻¹ = b*z.right⁻¹*t.u := by
    change _ = b*z.right⁻¹*z.target
    rw [he,Family.Origin.target,← mul_assoc,← mul_assoc,inv_mul_cancel_right]
  obtain ⟨g,_,_,hg,_⟩ := (system E B i).physical t (a := a) hl hr eq
  let π := Units.map (bar (M := M) F).toMonoidHom
  have fix : move (rowSpan F o.list) (π (L.P g)) = rowSpan F o.list :=
    o.required _ (L.normalize g)
  rw [show L.P g = p*z.left⁻¹ from hg,map_mul,map_inv] at fix
  have h := congrArg (fun U => move U (π z.left)) fix
  simpa only [← mul,inv_mul_cancel_right] using h

end GI.Auxiliary.SingleExponential.Layers
