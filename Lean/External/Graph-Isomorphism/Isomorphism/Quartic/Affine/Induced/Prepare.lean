module

public import Isomorphism.Quartic.Affine.Induced.Read
public import Isomorphism.Quartic.Affine.Induced.Matrix
public import Isomorphism.Quartic.Affine.Induced.Padding
public import Isomorphism.Quartic.Affine.Induced.Input
public import GIMachine.Quartic.Affine.Induced.Action
public import GIMachine.Quartic.Affine.Letters.Scale

@[expose] public section

/-!
# Preparing the short question from the ordered grid

The capacity exposed by the prefix program controls both the
enumeration of local images and the transversal calculation.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Induced

open Formula Image GI.Faithful GI.Vector.Affine GI.RAM.Quartic
open GI.RAM.Quartic.Aligned.Common GI.RAM.QuarticProjection.Inflation

variable {α : Type} {Γ : Context α} {a i : ℕ}

def request (A : Frame.Images) (z : Principal.Final a i) : Pull (Price.domainPower a i) where
  d := z.d
  N := z.N
  hd := z.hd
  hN := z.h.large
  p := z.p
  P := z.P
  M := z.M
  m := z.m
  u := z.u
  view := z.view
  n := z.C.width
  f := z.C.action
  allowed := A.allowed z.C z.v z.w
  hn := z.C.width_bound.trans ((le_max_left _ _).trans
    (Price.domain (a := a) (Inflated.le z.d z.N) (Price.module_bound z.h)))

namespace FinalData

variable {z : α → Principal.Final a i}

theorem known (A : Frame.Images) (solve : Merged.Visible A) (h : FinalData Γ z)
    (hw : Num Γ (fun t => GI.Quartic.workScale (z t).d)) :
    Known Γ (fun t => request A (z t)) := by
  let v := fun t => (z t).view
  have hb := Cap.fixed_power (visible_capacity i hw h.scale) (Letters.exponent a i)
  have limits := fun t => Letters.limits (z t).C (z t).hd (z t).h
  exact ⟨h.parent.degree,h.chain.width h.parent v,h.parent.perms,actions h.parent v h.chain,
    allowed A solve h.parent v h.chain (fun t => (z t).v) (fun t => (z t).w)
      h.source h.target hb (fun t => (limits t).2) (fun t => (limits t).1)⟩

end FinalData
end GI.RAM.First.Quartic.Inflation.Affine.Induced
