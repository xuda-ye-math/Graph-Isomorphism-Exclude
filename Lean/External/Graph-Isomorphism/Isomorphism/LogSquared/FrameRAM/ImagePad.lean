module

public import Isomorphism.LogSquared.FrameRAM.ImageReturn

@[expose] public section

/-! # Retain the passive permutation and pad the removed coordinates by identities -/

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

abbrev Universe (v : Node) := Full v.v.P.T v.Y

structure Model (v : Node) where
  perm : v.Universe →* Perm v.degree
  faithful : Function.Injective perm
  agrees : ∀ g, perm (v.v.q.incl g) = v.act g

variable (v : Node) (B : Finset v.v.P.I)

abbrev RemainingGroup := Full (v.v.P.without B).T v.Y

def pad : v.RemainingGroup B →* v.Universe where
  toFun g := (fun j => if h : j ∈ B then 1 else g.1 ⟨j,h⟩,g.2)
  map_one' := Prod.ext (funext fun j => by by_cases hj : j ∈ B <;> simp [hj]; rfl) rfl
  map_mul' g h := by
    refine Prod.ext (funext fun j => ?_) rfl
    by_cases hj : j ∈ B <;> simp [hj]; rfl

theorem pad_injective : Function.Injective (v.pad B) := by
  intro g h e
  have he := congrArg Prod.snd e
  refine Prod.ext (funext fun j => ?_) he
  have hw := congrFun (congrArg Prod.fst e) j.val
  have hneg : j.val ∉ B := j.property
  simp [pad,hneg] at hw
  exact hw

namespace Sheet
variable {b : Sheet} (p : b.node.Model) (x : b.Mark)

def numbering : Numbering x where
  degree := b.node.degree
  act := p.perm.comp ((b.node.pad b.B).comp (image x).subtype)
  faithful := p.faithful.comp ((b.node.pad_injective b.B).comp (image x).subtype_injective)

end Sheet

end Node

end GI.LogSquared.FrameRAM
end
