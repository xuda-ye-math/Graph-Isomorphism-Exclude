module

public import Isomorphism.LogSquared.FrameRAM.TrailTrans

@[expose] public section

/-! # Changing the marked subgroup without changing the coordinates -/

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
def start (a : Node) : Trail a a where
  prime := rfl
  degree := rfl
  limits := rfl
  site := Function.Embedding.refl _
  vec := Function.Embedding.refl _
  dual := Function.Embedding.refl _
  points := Equiv.refl _
  vec_site _ := rfl
  dual_site _ := rfl
  vec_mem y := iff_of_true ⟨y,rfl⟩ ⟨y.1,rfl⟩
  dual_mem y := iff_of_true ⟨y,rfl⟩ ⟨y.1,rfl⟩
  weight _ := rfl
  pad := MonoidHom.id _
  injective := Function.injective_id
  take := MonoidHom.id _
  covered g := ⟨g,rfl⟩
  round g := by
    refine Prod.ext (funext fun i => ?_) rfl
    have h : i ∉ deleted (a := a) (r := a) (Function.Embedding.refl _) := by
      rw [deleted_iff]
      exact not_not.mpr ⟨i,rfl⟩
    exact (ite_eq_right h).symm
  clip B g := by
    have h : B.image (Function.Embedding.refl _) = B := by ext; simp
    rw [h]
    rfl
  quiet _ _ := Iff.rfl
  fixes _ _ := Iff.rfl
  vector _ _ := Iff.rfl
  form _ _ := Iff.rfl

variable {r a : Node} (j : Trail r a)

def current (c : GeneratorCoset a.H) : Trail r (a.current c) where
  prime := j.prime
  degree := j.degree
  limits := j.limits
  site := j.site
  vec := j.vec
  dual := j.dual
  points := j.points
  vec_site := j.vec_site
  dual_site := j.dual_site
  vec_mem := j.vec_mem
  dual_mem := j.dual_mem
  weight := j.weight
  pad := j.pad
  injective := j.injective
  take := j.take
  covered g := j.covered g.val
  round := j.round
  clip := j.clip
  quiet := j.quiet
  fixes := j.fixes
  vector := j.vector
  form := j.form

def replay (h : 0 < a.B.n) : Trail r (Packet.replace a h) :=
  ⟨j.prime,j.degree,j.limits,j.site,j.vec,j.dual,j.points,j.vec_site,j.dual_site,
    j.vec_mem,j.dual_mem,j.weight,j.pad,j.injective,j.take,j.covered,j.round,j.clip,
    j.quiet,j.fixes,j.vector,j.form⟩

def playback (p : a.Model) (h : 0 < a.B.n) : (Packet.replace a h).Model :=
  ⟨p.perm,p.faithful,p.agrees⟩
end Trail

end Node

end GI.LogSquared.FrameRAM
end
