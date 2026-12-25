module

public import Isomorphism.LogSquared.CoreRAM.Clock
public import Isomorphism.SingleExponential.Ordinary.Radical.Bound
public import GIReduce.Bound.LogSquared.CoreSearch.Centralizer

@[expose] public section

/-!
# A small executable cap for the marked orbit

The table power is fixed outside the input loop. The permutation
packet supplies the cover degree and the request scale. No list of
length equal to the original factorial fuel is constructed.
-/

noncomputable section
set_option autoImplicit false
namespace GI.Quartic.Large.Linear.Jobs.VectorRAM.Radical.Orbit

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image
open GI.LogSquared.Wide.CoreSearch

theorem Section.short_bound (u : Section) (main : GI.CFSG) :
    u.adjusted.rows.length ≤ u.v.n ^ 2 * (Scales.mk u.d).P ^ orbitPower := by
  have hb := u.frame.input.orbit_bound u.simple u.perfect u.bounded main.aut.order
  rw [orbitPower,pow_mul]
  exact u.adjusted.orbit_length.trans (hb.trans (Nat.mul_le_mul_right _
    (Nat.pow_le_pow_left u.v.size.le _)))

theorem Visible.logSquared {α : Type} {Γ : Context α} {u : α → Section}
    (h : Visible Γ (fun i => (u i).frame)) (main : GI.CFSG)
    (hw : Num Γ (fun i => (Scales.mk (u i).d).P))
    (l : ∀ i, List (u i).v.G) (hl : PermList Γ (fun i => (l i).map (u i).v.act)) :
    PermList Γ (fun i => ((u i).adjusted.sifted (l i)).map (u i).v.act) := by
  have hk := (Cap.fixed_power h.degree 2).mul (Cap.fixed_power hw orbitPower)
  have ht := h.adjusted.at_cap hk (fun i => (u i).short_bound main)
  exact ht.sifted l hl

end GI.Quartic.Large.Linear.Jobs.VectorRAM.Radical.Orbit
end
