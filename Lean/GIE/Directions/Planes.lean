module

public import GIE.Directions.Deck

@[expose] public section

/-! # Affine hyperplanes move by the translated value of the next form -/

noncomputable section
namespace GIE.Directions

set_option maxHeartbeats 950000
set_option maxRecDepth 4800
set_option exponentiation.threshold 4096
open GI GI.FiniteAlgebra GI.Vector.Coordinates Module
open GI.LogSquared.Wide.Wire.LeafPlay GI.Vector.Affine GI.Vector.Affine.Frame.Chief
attribute [local instance] GI.Vector.Affine.Frame.FourthPower.spaceGroup
  GI.Vector.Affine.Frame.FourthPower.spaceModule
open scoped Classical

open scoped Root
open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.Quartic
open GI.RAM.First.Quartic.Inflation.Affine GI.RAM.First.Labels
open GI.LogSquared GI.LogSquared.Wide.Wire.CoordinatePlay
open GI.LogSquared.Coordinates.Native
open GIE.Positions
variable {α : Type} {Γ : Context α} {x : α → Root}

namespace Deck

variable (d : Deck)

abbrev Ground := d.Index × ZMod d.root.p

theorem pull_form (i : d.Index) (g : d.root.N.G) (w : d.root.N.V) :
    d.form (d.step i g) (d.root.N.action.act g w) = d.form i w := by
  rw [at_step]
  change d.form i (d.root.N.action.act g⁻¹ (d.root.N.action.act g w)) = _
  rw [← LinearRight.act_mul,mul_inv_cancel,LinearRight.act_one]

variable (a : Job d.root.N)

def planes : RightAction d.root.N.G d.Ground where
  act y g := (d.step y.1 g,y.2 + d.form (d.step y.1 g) (a.f g))
  act_one y := by
    rw [show d.step y.1 1 = y.1 from d.action.act_one _,d.root.N.action.cocycle_one a.f a.cocycle,
      map_zero,add_zero]
  act_mul y g h := by
    rw [show d.step y.1 (g*h) = d.step (d.step y.1 g) h from d.action.act_mul ..,a.cocycle,
      map_add,d.pull_form,add_assoc]

abbrev size := d.count * d.root.p

def encode : d.Ground ≃ Fin d.size :=
  let e : ZMod d.root.p ≃ Fin d.root.p :=
    { toFun := fun c => ⟨c.val,c.val_lt⟩
      invFun := fun j => j.val
      left_inv := ZMod.natCast_zmod_val
      right_inv := fun j => Fin.ext (by exact (ZMod.val_natCast _ _).trans (Nat.mod_eq_of_lt j.isLt)) }
  ((Equiv.refl d.Index).prodCongr e).trans finProdFinEquiv

def origin (i : d.Index) := d.encode (i,0)

def perm : d.root.N.G →* Equiv.Perm (Fin d.size) :=
  d.encode.permCongrHom.toMonoidHom.comp (d.planes a).toPerm

theorem direct (g : d.root.N.G) (y : d.Ground) :
    (d.perm a g)⁻¹ (d.encode y) = d.encode ((d.planes a).act y g) := by
  rw [← map_inv]
  change d.encode (((d.planes a).toPerm g⁻¹) (d.encode.symm (d.encode y))) = _
  rw [Equiv.symm_apply_apply, RightAction.toPerm_apply, inv_inv]

theorem fixed (g : d.root.N.G) (h : a.f g⁻¹ = 0) (i : d.Index) :
    ∃ j, d.perm a g (d.origin i) = d.origin j := by
  refine ⟨d.step i g⁻¹,?_⟩
  rw [← inv_inv (d.perm a g),← map_inv,origin,d.direct]
  simp only [planes,h,map_zero,add_zero,origin]

theorem shifted (surj : Function.Surjective a.f) :
    ∃ g, ∃ i, ∀ j, d.perm a g (d.origin i) ≠ d.origin j := by
  obtain ⟨w,nz⟩ := hits d.root
  obtain ⟨g,rfl⟩ := surj w
  obtain ⟨i,hi⟩ := d.covers g⁻¹
  refine ⟨g⁻¹,i,fun j hj => nz ?_⟩
  have e : d.form (d.step i g) = seed d.root := by
    rw [at_step,hi,atPoint,← RightAction.act_mul,inv_mul_cancel,RightAction.act_one]
  rw [map_inv,origin,d.direct,origin] at hj
  have b := congrArg Prod.snd (d.encode.injective hj)
  change 0 + d.form (d.step i g) (a.f g) = 0 at b
  rwa [zero_add,e] at b

end Deck

end GIE.Directions
