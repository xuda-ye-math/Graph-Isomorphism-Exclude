module

public import Isomorphism.LogSquared.FrameRAM.StrataLayoutSupply
public import Isomorphism.LogSquared.FrameRAM.CascadeDualScheduled

@[expose] public section

/-! # Reconstruct either kind of legal page from its chart and the initial parameters -/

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

namespace Scope
variable {α : Type} {Γ : Formula.Context α}
variable {s : α → Scope} {x : α → Page}
abbrev family (s : α → Scope) (x : α → Page) := fun i => (s i).admits (x i)

theorem allowed (h : Allowance Γ (fun i => (s i).r) (fun i => (s i).W))
    (a : ∀ i, (s i).Sound (x i)) : Allowance Γ (fun i => (x i).rate.r) (fun i => (x i).rate.W) := by
  rw [funext (fun i => (a i).sameR),funext (fun i => (a i).sameW)]
  exact h

theorem identify (first : ∀ i, (x i).chart = [])
    (sound : ∀ i, (s i).Sound (x i))
    (t : Allowance Γ (fun i => (s i).r) (fun i => (s i).W))
    (init : ∀ h : ∀ i, family s x i (x i),
      ∃ d, Exhibit Γ (controls (F := family s x) x h) d)
    (y : α → Page) (hy : ∀ i, family s x i (y i))
    (hw : Word Γ (fun i => (y i).chart)) (tag : UniformTag y) :
    ∃ d, Exhibit Γ (controls (F := family s x) y hy) d := by
  have a : ∀ i, (s i).Sound (y i) := fun i => valid (sound i) (hy i)
  rcases tag with h | h
  · have eq : y = x := by
      funext i
      rcases hy i with e | ⟨b,e,_,_⟩
      · exact e
      exact False.elim (b.nonempty (by rw [← e]; exact List.length_eq_zero_iff.mp (h i)))
    subst y
    exact init hy
  have k (i) : ∃ b : Archive, y i = b.page := by
    rcases hy i with e | ⟨b,e,_,_⟩
    · exact False.elim (h i (by rw [e,first i]; rfl))
    exact ⟨b,e⟩
  choose b e using k
  have eq : y = fun i => (b i).page := funext e
  subst y
  exact ⟨_,(Archive.decode (b := b) hw).exhibit (F := family s x) hy (allowed t a)⟩

end Scope
end Layout

end GI.LogSquared.FrameRAM.ListedPair.Strata
end
