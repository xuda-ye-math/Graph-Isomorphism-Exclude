module

public import Isomorphism.SingleExponential.Ordinary.Radical.Selection
public import GIReduce.Vector.Homogeneous.SingleExponential.Atoms.Orbit
public import GITheory.Bound.SingleExponential.Scale
public import GIMachine.First.Cap.Log

@[expose] public section

/-!
# The concrete orbit cap at single-exponential work

The comparison reads only conjugated lifts modulo the visible kernel.
The number of rounds is the original degree squared times a fixed
power of the work allowance. This cap suffices for the selected atom,
including the regular and small alternating cases.
-/

noncomputable section

namespace GI.Quartic.Large.Linear.Jobs.VectorRAM.Radical.Orbit

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image
open GI.Service GI.Vector.Homogeneous.Split
open GI.RAM.First.Quartic.Inflation.Affine.Height

open GI.Tables.Fixed GI.Simple GI.SingleExponential

namespace Section

variable (u : Section)

theorem orbit_length : u.rows.length ≤
    Nat.card (Set.range ((Atoms.conjugation u.π).act (u.π u.a))) := by
  have : Finite u.v.G := Finite.of_injective _ u.v.faithful
  have : Finite u.L := Finite.of_surjective _ u.onto
  let f := OrbitTest.value (Atoms.conjugation u.π) (u.π u.a)
  have hm (y : u.Y) : f y ∈ Set.range ((Atoms.conjugation u.π).act (u.π u.a)) := by
    induction y using Quotient.inductionOn with
    | _ g => exact ⟨g,rfl⟩
  rw [← u.number_eq,← Nat.card_eq_fintype_card]
  exact Nat.card_le_card_of_injective (fun y => ⟨f y,hm y⟩) (fun _ _ he =>
    OrbitTest.value_injective _ _ (congrArg Subtype.val he))

theorem adjusted_bound {c : ℕ} (hc : ExceptionalOrder.{0} u.d c) (hd : 5 ≤ u.d) :
    u.adjusted.rows.length ≤
      u.v.n ^ 2 * ((GI.SingleExponential.workScale u.d ^ 64) ^ sparseExponent c 0) ^ 3 := by
  refine u.adjusted.orbit_length.trans ?_
  have hb := u.frame.input.orbit_bound u.simple u.perfect u.bounded hc
  exact hb.trans (Nat.mul_le_mul (Nat.pow_le_pow_left u.v.size.le _)
    (Nat.pow_le_pow_left (Nat.pow_le_pow_left
      (request_le_work_pow ((by decide : 2 ≤ 5).trans hd)) _) _))

end Section

namespace Visible

variable {α : Type} {Γ : Context α} {u : α → Section}
    (h : Visible Γ (fun i => (u i).frame))

include h

theorem singleExponential {c : ℕ}
    (hc : ∀ i, ExceptionalOrder.{0} (u i).d c) (hd : ∀ i, 5 ≤ (u i).d)
    (hw : Num Γ (fun i => GI.SingleExponential.workScale (u i).d))
    (l : ∀ i, List (u i).v.G) (hl : PermList Γ (fun i => (l i).map (u i).v.act)) :
    PermList Γ (fun i => ((u i).adjusted.sifted (l i)).map (u i).v.act) := by
  have hk := (Cap.fixed_power h.degree 2).mul
    (Cap.fixed_power (Cap.fixed_power (Cap.fixed_power hw 64) (sparseExponent c 0)) 3)
  have ht := h.adjusted.at_cap hk (fun i => (u i).adjusted_bound (hc i) (hd i))
  exact ht.sifted l hl

end Visible

end GI.Quartic.Large.Linear.Jobs.VectorRAM.Radical.Orbit

