module

public import Isomorphism.LogSquared.FrameRAM.PacketPlayback
public import Isomorphism.LogSquared.FrameRAM.PacketSize

@[expose] public section

/-! # Root coordinates for a question reached by a sequence of restrictions -/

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
abbrev total (v : Node) := named v.v.P.L (MonoidHom.id v.Universe)

def deleted {r a : Node} (s : a.v.P.I ↪ r.v.P.I) : Finset r.v.P.I :=
  Finset.univ.filter (fun j => j ∉ Set.range s)

theorem deleted_iff {r a : Node} (s : a.v.P.I ↪ r.v.P.I) (j : r.v.P.I) :
    j ∈ deleted (r := r) (a := a) s ↔ j ∉ Set.range s := by simp [deleted]
end Trail

open Trail in
structure Trail (r a : Node) where
  prime : a.p = r.p
  degree : a.degree = r.degree
  limits : a.z = r.z
  site : a.v.P.I ↪ r.v.P.I
  vec : a.axes.Vectors ↪ r.axes.Vectors
  dual : a.axes.Forms ↪ r.axes.Forms
  points : a.Y ≃ r.Y
  vec_site : ∀ y, (vec y).1 = site y.1
  dual_site : ∀ y, (dual y).1 = site y.1
  vec_mem : ∀ y, y ∈ Set.range vec ↔ y.1 ∈ Set.range site
  dual_mem : ∀ y, y ∈ Set.range dual ↔ y.1 ∈ Set.range site
  weight : ∀ j, a.v.P.u j = r.v.P.u (site j)
  pad : a.Universe →* r.Universe
  injective : Function.Injective pad
  take : r.Universe →* a.Universe
  covered : ∀ g : a.H, ∃ h : r.H, take (r.v.q.incl h) = a.v.q.incl g
  round : ∀ g, pad (take g) = Model.clip (v := r) (deleted (r := r) (a := a) site) g
  clip : ∀ B g, pad (Model.clip (v := a) B g) = Model.clip (v := r) (B.image site) (pad g)
  quiet : ∀ g j, g.1 (site j) = 1 ↔ (take g).1 j = 1
  fixes : ∀ g y, g.2⁻¹ (points y) = points y ↔ (take g).2⁻¹ y = y
  vector : ∀ g y, g ∈ (total r).atVector (vec y) ↔ take g ∈ (total a).atVector y
  form : ∀ g y, g ∈ (total r).atForm (dual y) ↔ take g ∈ (total a).atForm y

namespace Trail
variable {r a : Node}
abbrev omitSet (j : Trail r a) := deleted (r := r) (a := a) j.site

def Aligned (j : Trail r a) (ρ : r.Model) (p : a.Model) : Prop :=
  ∀ g, HEq (p.perm g) (ρ.perm (j.pad g))
end Trail

end Node

end GI.LogSquared.FrameRAM
end
