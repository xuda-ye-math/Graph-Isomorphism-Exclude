module

public import Isomorphism.LogSquared.FrameRAM.MovesOperators
public import Isomorphism.LogSquared.FrameRAM.PlaneRead

@[expose] public section

/-! # Realize a regular commuting operator algebra as a field -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

namespace Node
open GI.RAM.First.Quartic.LabelScheme
open scoped _root_.Classical
open GI.LogSquared.Models GI.LogSquared.Wide.Wire.CoordinatePlay.PrefixRead
open GI.Service GI.RAM.ShortRead GI.RAM.Auxiliary.SingleExponential
open GI.Vector.Affine GI.RAM.First.Quartic.Inflation.Affine
namespace Moves
variable {p : ℕ} [Fact p.Prime] (a : Moves p)

instance finiteRing : Finite a.ring := by
  let _ : Finite (End (ZMod p) a.V) :=
    Finite.of_injective (fun x => ⇑x) LinearMap.coe_injective
  exact Finite.of_injective _ (Subtype.val_injective (p := fun u => u ∈ a.ring))

theorem isField [Nontrivial a.V]
    (hc : ∀ u ∈ a.ring, ∀ v ∈ a.ring, u*v = v*u)
    (hr : ∀ u ∈ a.ring, u ≠ 0 → Function.Injective u) : IsField a.ring where
  exists_pair_ne := ⟨0,1,zero_ne_one⟩
  mul_comm x y := Subtype.ext (hc x.val x.property y.val y.property)
  mul_inv_cancel {x} h := by
    have u : IsUnit x := by
      by_contra ne
      apply LinearRight.nonunit_kernel ne
      exact LinearMap.ker_eq_bot.mpr (hr x.val x.property (fun he => h (Subtype.ext he)))
    obtain ⟨x,rfl⟩ := u
    exact ⟨↑x⁻¹,x.mul_inv⟩

def plane (h : IsField a.ring) : Plane p := by
  letI : Field a.ring := h.toField
  exact { F := a.ring
          V := a.V
          law := ⟨fun _ _ _ => rfl⟩
          e := a.frame.opData.dimension
          n := a.n
          b := a.frame.opBasis
          c := a.b }
end Moves

end Node

end GI.LogSquared.FrameRAM
end
