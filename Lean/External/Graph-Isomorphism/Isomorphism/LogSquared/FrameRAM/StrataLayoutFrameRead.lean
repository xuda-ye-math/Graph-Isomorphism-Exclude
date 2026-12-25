module

public import Isomorphism.LogSquared.FrameRAM.StrataLayoutFrame

@[expose] public section

/-! # Accessing a paired column frame and the projective action -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM.ListedPair.Strata

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.ShortRead
open GI.Faithful GI.FiniteAlgebra.Transport GI.Position GI.Position.Batches
open scoped _root_.Classical

open GI.LogSquared.Models GI.RAM.First.Affine.Chart
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.RAM.First.Quartic.LabelScheme GI.LogSquared.Wide.Wire.CoordinatePlay.PrefixRead
open Node
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open GI.RAM.QuarticProjection GI.RAM.First.Quartic.Inflation
open GI.LogSquared.Wide.Wire.CoordinatePlay
open GI.RAM.Quartic
open Node.Local Node.Local.Tape GI.RAM.Auxiliary.SingleExponential.Double
open Cascade Cascade.Dual GI.LogSquared.Positions DualAxis FrameTree FrameTree.Levels
open GI.Service
attribute [local instance] Node.restrict Node.tower Node.coeffAlg Node.coeffTower Node.oppTower Node.eqH
namespace Layout
open GI.RAM.Auxiliary.SingleExponential BasisRAM
open scoped GI.LogSquared.Positions.Mixed.Stack
open Module
namespace ColumnFrame
variable {α : Type} {Γ : Formula.Context α} {d : α → ColumnFrame}

structure Read (Γ : Formula.Context α) (d : α → ColumnFrame) : Prop where
  field : Nonunit.Visible Γ (fun i => (d i).b)
  dim : Num Γ (fun i => (d i).t.n)
  rank : Num Γ (fun i => (d i).t.r)
  seeds : PermList Γ (fun i => (d i).t.seeds.entries.map (d i).act)
  left : Word Γ (fun i => Stacks.put (d i).b (d i).t.x)
  right : Word Γ (fun i => Stacks.put (d i).b (d i).t.y)
  motion : ∀ {β : Type} {Δ : Formula.Context β} {e : β → α}, Inclusion Γ Δ e →
    ∀ g : ∀ i, (d (e i)).t.H, Scan.Table Δ (fun i => (d (e i)).act (g i)) →
      Stacks.MatrixRead Δ (fun i => (d (e i)).b) (fun i => (d (e i)).t.ρ.act (g i))

namespace Read
variable (h : Read Γ d)
include h

theorem normal (r : Junction.Read Γ (fun i => (d i).a))
    {β : Type} {Δ : Formula.Context β} {e : β → α} (inc : Inclusion Γ Δ e)
    (g : ∀ i, (d (e i)).t.H) (hg : Scan.Table Δ (fun i => (d (e i)).act (g i))) :
    Stacks.MatrixRead Δ (fun i => (d (e i)).b)
      (fun i => (Ordinary.normalize (d (e i)).t.ρ).act (g i)) := by
  intro γ Ω v sub j l hj hl
  have u := Loaded.extend inc sub
  have one : Scan.Table Ω (fun i => (d (e (v i))).act 1) :=
    Node.Summand.Assembly.neutralImage (fun i => (d (e (v i))).act) (r.total.weaken u)
  exact ColumnRows.normalize (h.field.weaken u) (fun i => (d (e (v i))).t.ρ)
    (fun i => g (v i)) j l (h.motion u (fun _ => 1) one (Δ := Ω) (u := id)
      ⟨id,fun _ _ => rfl⟩ j j hj hj)
    (h.motion inc g hg sub j l hj hl)

end Read
end ColumnFrame
end Layout

end GI.LogSquared.FrameRAM.ListedPair.Strata
end
