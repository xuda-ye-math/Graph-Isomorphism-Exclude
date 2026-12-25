module

public import GIE.Affine.Factor
public import GIE.Directions.Planes
public import GIE.Layers.Points

@[expose] public section

/-! # The translation part of the action on the complemented chief factor -/

noncomputable section
namespace GIE.Descent.Gap

set_option maxHeartbeats 1150000
set_option maxRecDepth 4800
set_option exponentiation.threshold 4096
open GI GI.FiniteAlgebra GI.LogSquared GI.LogSquared.QuotientChief
open GI.Vector.Affine GI.Vector.Affine.Frame.Chief GI.LogSquared.Wide.Wire.LeafPlay
open GIE.Directions
open scoped Classical Elementary IsMulCommutative

variable (q : Gap) (h : q.comm)

theorem killed : q.B ≤ q.proj.ker := (QuotientGroup.ker_mk' q.B).ge

abbrev complement (h : q.comm) := q.retract q.proj (q.comm_split h) q.killed

theorem residue_image (h : q.comm) (g : q.R) :
    (q.proj g)⁻¹ * q.complement h g ∈ q.mainFactor := by
  have e := q.U.inv_mem (q.residue g)
  rw [mul_inv_rev,inv_inv] at e
  exact ⟨_,e,by rw [map_mul,map_inv]; rfl⟩

abbrev shift (h : q.comm) (g : q.R) : (q.abelian h).interval.V :=
  GI.Faithful.Layer.offset (q.abelian h).interval.M
    (Elementary.proj (B := bottom q.low)) (q.complement h) (q.residue_image h) g

theorem shift_spec (g : q.R) :
    (q.shift h g).toMul.val = (q.proj g)⁻¹ * q.complement h g := rfl

theorem shift_trivial (g : q.R) (hg : g ∈ q.P) : q.shift h g = 0 := by
  apply Additive.toMul.injective
  apply Subtype.ext
  rw [q.shift_spec,complement,q.retract_left _ _ _ hg,inv_mul_cancel]
  rfl

theorem shift_upper (g : q.R) (hg : g ∈ q.U) :
    q.proj g⁻¹ = (q.shift h g).toMul.val := by
  rw [q.shift_spec,complement,q.retract_right _ _ _ hg,mul_one,map_inv]

theorem shift_surjective : Function.Surjective (q.shift h) := by
  intro y
  obtain ⟨z,hz,e⟩ := (show y.toMul.val ∈ q.U.map q.proj from y.toMul.property)
  refine ⟨z⁻¹,Additive.toMul.injective (Subtype.ext ?_)⟩
  rw [← q.shift_upper h _ (q.U.inv_mem hz),inv_inv,e]

def motion (h : q.comm) : Job (q.abelian h).interval.frame where
  f := q.shift h
  cocycle := GI.Faithful.Layer.offset_cocycle (q.abelian h).interval.M
    (Elementary.proj (B := bottom q.low)) (q.complement h) (q.residue_image h)
    (q.abelian h).interval.q
  target := 0

abbrev board (h : q.comm) (main : GI.CFSG) := deck (q.abelian h) main

def affineCertificate (h : q.comm) (main : GI.CFSG) : Certificate q :=
  q.certify ((q.board h main).perm (q.motion h)) (q.board h main).origin
    (fun g hg => (q.board h main).fixed (q.motion h) g (q.shift_trivial h _ (q.P.inv_mem hg)))
    ((q.board h main).shifted (q.motion h) (q.shift_surjective h))

end GIE.Descent.Gap
