module

public import Isomorphism.LogSquared.ModelRAM.Quantify

@[expose] public section

/-! # Coordinate tests for the field laws -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.ModelPlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open GI.RAM.Quartic
open GI.LogSquared.Models

variable {α : Type} {Γ : Formula.Context α}

open GI.RAM.First.Quartic.LabelScheme (bit_eq_num bit_forall bit_exists)
open GI.RAM.Quartic.Affine.Radical (vector_word vector_at)

variable {u : α → Format} {x y c : ∀ i, (u i).V}

open GI.LogSquared.Models.PowerCode (unitVector)

variable (hc : Value Γ u c) (s : Supply Γ u)
include hc s

theorem assoc :
    Num Γ (fun i => bit (∀ x y z, PowerCode.product (c i) (PowerCode.product (c i) x y) z =
      PowerCode.product (c i) x (PowerCode.product (c i) y z))) := by
  apply s.all
  apply s.next.all
  apply s.next.next.all
  have w := s.next.next.next
  have k := hc.up.up.up
  have a := s.here.up.up
  have b := s.next.here.up
  have d := s.next.next.here
  exact ((a.mul b k w).mul d k w).eq (a.mul (b.mul d k w) k w) w

theorem comm :
    Num Γ (fun i => bit (∀ x y, PowerCode.product (c i) x y =
      PowerCode.product (c i) y x)) := by
  apply s.all
  apply s.next.all
  have w := s.next.next
  have a := s.here.up
  have b := s.next.here
  exact (a.mul b hc.up.up w).eq (b.mul a hc.up.up w) w

theorem identity :
    Num Γ (fun i => bit (∀ x, PowerCode.product (c i) (unitVector 0) x = x)) := by
  apply s.all
  exact (s.next.one.mul s.here hc.up s.next).eq s.here s.next

theorem distrib :
    Num Γ (fun i => bit (∀ x y z, PowerCode.product (c i) x (y + z) =
      PowerCode.product (c i) x y + PowerCode.product (c i) x z)) := by
  apply s.all
  apply s.next.all
  apply s.next.next.all
  have w := s.next.next.next
  have k := hc.up.up.up
  have a := s.here.up.up
  have b := s.next.here.up
  have d := s.next.next.here
  exact (a.mul (b.add d w) k w).eq ((a.mul b k w).add (a.mul d k w) w) w

end GI.LogSquared.Wide.Wire.ModelPlay
end
