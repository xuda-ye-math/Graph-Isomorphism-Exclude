module

public import Isomorphism.LogSquared.PowerRAM.Left

@[expose] public section

/-! # A single comparison at a node of the child-image tower -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.PowerPlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.First.Quartic.Inflation
open GI.RAM.Quartic GI.RAM.Quartic.Focus GI.Faithful GI.Faithful.Ordinary
open GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.LogSquared.Feedback GI.LogSquared.Wide.Focused

open GI.Tables GI.Tables.Fixed GI.Faithful.Ordinary.Table.Local
open GI.Vector.Homogeneous.Terminal

open GI.LogSquared.Wide.Wire.TablesRun GI.ChiefStep
open GI.RAM.Quartic.Aligned.Common
open GI.Graph.FirstPlans.Frame.Layers (packet columns)
open GI.Quartic.OrdinaryRAM (Call)

variable {α : Type} {Γ : Formula.Context α}

open GI.RAM.ShortRead
open GI.LogSquared.Wide.Wire.FactorPlay
structure Visit where
  x : Fiber
  n : ℕ
  m : ℕ
  ρ : RightAction x.H (Fin n)
  σ : RightAction x.H (Fin m)
  p : Layer ρ σ
  a : Fin m
  c : Cells x.H n
  u : x.H
  l : List (σ.stabilizer a)
  covers : Image.Covers (p.children a).action l
  fits : (p.children a).points.length ≤ Wide.width x.X.d x.X.w

namespace Visit
variable (v : Visit)
abbrev grid := v.p.grid v.a v.c v.u
abbrev b : Board := ⟨v.x,v.grid⟩
abbrev raw := Blocks.raw v.x.D.base v.p v.a v.c v.u
abbrev tops := Star.tops v.p v.a v.l
abbrev choices := Star.allowed v.grid v.tops
abbrev right := v.p.right v.x.D.base v.a v.u

abbrev step := v.x.room.step v.x.D.base v.p v.a v.c v.u v.l v.covers v.x.R.classBound
  (Factors.kernel v.x.D v.ρ) v.fits []
abbrev program := Gate.send v.x.h.fits.cap v.step

variable (z : v.b.Match) (hz : z ∈ v.choices)

abbrev cross : Crossing where
  x := v.x
  q := v.b.n
  positive := v.p.positive v.a
  fits := v.fits
  W := (v.p.children v.a).action.toPerm.range
  bound := Row.child_class v.p v.a v.x.R.classBound (Factors.kernel v.x.D v.ρ)
  left := Star.left z v.tops
  right := v.right
  hl := Star.left_inside v.p v.a v.c v.u v.l v.covers z hz
  hr := Star.right_inside v.x.D.base v.p v.a v.u

end Visit

structure Selected (Γ : Formula.Context α) (v : α → Visit) : Prop where
  phys : Physical Γ (fun i => (v i).x.X)
  coord : Coordinates Γ (fun i => (v i).x)
  raw : Word Γ (fun i => (v i).raw.encode)
  tops : PermList Γ (fun i => (v i).tops)

end GI.LogSquared.Wide.Wire.PowerPlay
end
