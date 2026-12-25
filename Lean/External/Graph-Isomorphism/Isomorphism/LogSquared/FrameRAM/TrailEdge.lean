module

public import Isomorphism.LogSquared.FrameRAM.TrailTrans

@[expose] public section

/-! # A single supported descent in the ambient product -/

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
variable {b : Sheet} {x : b.Mark} (c : Sheet.Descent x) (p : b.node.Model)

def restrictTo (b : Sheet) : b.node.Universe →* b.node.RemainingGroup b.B where
  toFun g := (fun j => g.1 j.val,g.2)
  map_one' := rfl
  map_mul' _ _ := rfl

theorem restore (b : Sheet) (g : b.node.Universe) :
    b.node.pad b.B (restrictTo b g) = Model.clip (v := b.node) b.B g := by
  refine Prod.ext (funext fun j => ?_) rfl
  by_cases h : j ∈ b.B <;> simp [Node.pad,Model.clip,h]; rfl

abbrev sites (b : Sheet) : (b.node.v.P.without b.B).I ↪ b.node.v.P.I :=
  ⟨Subtype.val,Subtype.val_injective⟩

theorem kept (b : Sheet) (y : b.node.v.P.I) : y ∈ Set.range (sites b) ↔ y ∉ b.B := by
  constructor
  · rintro ⟨z,rfl⟩
    exact z.property
  exact fun h => ⟨⟨y,h⟩,rfl⟩

theorem dropped :
    deleted (r := b.node) (a := c.child p) (sites b) = b.B := by
  ext y
  erw [deleted_iff (r := b.node) (a := c.child p),kept,not_not]

def edge : Trail b.node (c.child p) where
  prime := rfl
  degree := rfl
  limits := rfl
  site := sites b
  vec := ⟨c.vector p,c.vector_injective p⟩
  dual := ⟨c.form p,c.form_injective p⟩
  points := Equiv.refl _
  vec_site _ := rfl
  dual_site _ := rfl
  vec_mem y := (c.vector_mem p y).trans (kept b y.1).symm
  dual_mem y := (c.form_mem p y).trans (kept b y.1).symm
  weight _ := rfl
  pad := b.node.pad b.B
  injective := b.node.pad_injective b.B
  take := restrictTo b
  covered g := by
    obtain ⟨y,hy⟩ := Sheet.onto x (c.inside g)
    refine ⟨y.val.val,b.node.pad_injective b.B ?_⟩
    erw [restore,Model.clip_eq]
    exact congrArg (b.node.pad b.B) (congrArg Subtype.val hy)
  round g := by rw [dropped c p]; exact restore b g
  clip B g := c.pad_clip (p := p) B g
  quiet _ _ := Iff.rfl
  fixes _ _ := Iff.rfl
  vector _ _ := Iff.rfl
  form _ _ := Iff.rfl
end Trail

end Node

end GI.LogSquared.FrameRAM
end
