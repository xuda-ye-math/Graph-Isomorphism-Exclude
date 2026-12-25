module

public import Isomorphism.LogSquared.FrameRAM.TrailMask

@[expose] public section

/-! # Flattening chains of restrictions -/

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
open GI.LogSquared.Positions GI.Service
attribute [local instance] Node.restrict Node.tower Node.coeffAlg Node.coeffTower Node.oppTower Node.eqH

namespace Trail
variable {r a b : Node} (j : Trail r a) (k : Trail a b)

def trans : Trail r b where
  prime := k.prime.trans j.prime
  degree := k.degree.trans j.degree
  limits := k.limits.trans j.limits
  site := k.site.trans j.site
  vec := k.vec.trans j.vec
  dual := k.dual.trans j.dual
  points := k.points.trans j.points
  vec_site y := (j.vec_site (k.vec y)).trans (congrArg j.site (k.vec_site y))
  dual_site y := (j.dual_site (k.dual y)).trans (congrArg j.site (k.dual_site y))
  vec_mem y := range_trans j.site k.site j.vec k.vec y Sigma.fst Sigma.fst j.vec_site
    (j.vec_mem y) k.vec_mem
  dual_mem y := range_trans j.site k.site j.dual k.dual y Sigma.fst Sigma.fst j.dual_site
    (j.dual_mem y) k.dual_mem
  weight x := (k.weight x).trans (j.weight (k.site x))
  pad := j.pad.comp k.pad
  injective := j.injective.comp k.injective
  take := k.take.comp j.take
  covered g := by
    obtain ⟨x,hx⟩ := k.covered g
    obtain ⟨y,hy⟩ := j.covered x
    exact ⟨y,(congrArg k.take hy).trans hx⟩
  round g := by
    simp only [MonoidHom.comp_apply,k.round,j.clip,j.round,deleted_trans,combine]
  clip B g := by
    simp only [MonoidHom.comp_apply,k.clip,j.clip,Finset.image_image]
    rfl
  quiet g x := (j.quiet g (k.site x)).trans (k.quiet (j.take g) x)
  fixes g y := (j.fixes g (k.points y)).trans (k.fixes (j.take g) y)
  vector g y := (j.vector g (k.vec y)).trans (k.vector (j.take g) y)
  form g y := (j.form g (k.dual y)).trans (k.form (j.take g) y)

theorem Aligned.trans {j : Trail r a} {k : Trail a b} {ρ : r.Model} {p : a.Model} {q : b.Model}
    (h : j.Aligned ρ p) (e : k.Aligned p q) : (j.trans k).Aligned ρ q :=
  fun g => HEq.trans (e g) (h (k.pad g))
end Trail

end Node

end GI.LogSquared.FrameRAM
end
