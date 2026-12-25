module

public import Isomorphism.LogSquared.FrameRAM.SweepNode

@[expose] public section

/-! # Transfer the batch constraint from the restricted subgroup to the original action -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

namespace Node
attribute [local instance] restrict tower
variable {a : α → Node}

open GI.LogSquared.Positions
variable (v : Node) (c : GeneratorCoset v.H) (B : Finset v.v.P.I)
local notation "J" => (v.ambient c)
local notation "u" => (v.current c)

theorem shiftRestricts (L : Set J) (h : (u).Restricts B L) :
    v.Restricts B ((fun g : J => g.val*c.rep) '' L) := by
  intro P he hp x hx hall
  obtain ⟨b,hb,rfl⟩ := hx
  have _ := he.1
  have sub : P ≤ J := by
    intro g hg
    obtain ⟨y,_,ey⟩ := hall g hg
    rw [← mul_assoc] at ey
    have e : y.val = g*b.val := mul_right_cancel ey
    rw [show g = y.val*b.val⁻¹ by rw [e,mul_inv_cancel_right]]
    exact (J).mul_mem y.property ((J).inv_mem b.property)
  have hm : (u).axes.eligible v.z.t (P.subgroupOf J) := by
    refine ⟨Movement.perfect_inside J sub,?_⟩
    have eq := Passive.amount v.axes (J).subtype (P.subgroupOf J)
    rw [Subgroup.subgroupOf_map_subtype,inf_eq_left.mpr sub] at eq
    exact eq.ge.trans he.2
  have hi : P.subgroupOf J ≤ (u).inside B := by
    intro g hg
    have e := (supported_iff _ _ _ _).mp (hp (show g.val ∈ P from hg))
    exact (supported_iff _ _ _ _).mpr ⟨e.1,e.2⟩
  have hd : ∀ g ∈ P.subgroupOf J, g*b ∈ L := by
    intro g hg
    obtain ⟨y,hy,e⟩ := hall g.val hg
    rw [← mul_assoc] at e
    have eq : y = g*b := Subtype.ext (mul_right_cancel e)
    exact eq ▸ hy
  intro g hg
  exact h (P.subgroupOf J) hm hi b hb hd ⟨g,sub hg⟩ hg

end Node

end GI.LogSquared.FrameRAM
end
