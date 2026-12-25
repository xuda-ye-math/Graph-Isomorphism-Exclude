module

public import Isomorphism.LogSquared.FrameRAM.PassiveChart
public import Isomorphism.LogSquared.CoordinateRAM.PointReplyTransfer

@[expose] public section

/-! # Transfer arbitrary elements using the two ordered copies of the same generators -/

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
open GI.LogSquared.Wide.Wire.CoordinatePlay

namespace PassiveView
variable {r W : α → ℕ} {b : ∀ i, PassiveView (a i) (r i) (W i)}
    {u : ∀ i, Chart (b i)}

structure Paired (Γ : Formula.Context α) {a : α → Node} {r W : α → ℕ}
    {b : ∀ i, PassiveView (a i) (r i) (W i)} (u : ∀ i, Chart (b i)) : Prop where
  degree : Num Γ (fun i => (u i).degree)
  seeds : PermList Γ (fun i => (a i).seeds.map (u i).read)

namespace Paired
variable (w : Paired Γ u) (h : Data Γ a)

include w in
theorem pull {β : Type} {Δ : Formula.Context β} {e : β → α} (inc : Inclusion Γ Δ e) :
    Paired Δ (a := a ∘ e) (b := fun i => b (e i)) (fun i => u (e i)) :=
  ⟨w.degree.weaken inc,w.seeds.weaken inc⟩

include w h

theorem original (g : ∀ i, (a i).H) (hg : Scan.Table Γ (fun i => (u i).read (g i))) :
    Scan.Table Γ (fun i => (a i).act (g i)) := by
  have xs := Atom.Lift.transfer (G := fun i => (a i).H)
    (fun i => (u i).read) (fun i => (a i).act) (fun i => (u i).node.faithful)
    (fun i => (a i).seeds) (fun i => [g i]) (fun i => (a i).seed_top)
    w.degree h.degree w.seeds h.seeds ((Num.const Γ 1).put.append (Word.append hg (Word.const Γ [])))
  exact xs.get h.degree (i := fun _ => ⟨0,Nat.lt_succ_self 0⟩) (Num.const Γ 0)

theorem data : Data Γ (fun i => (u i).node) := by
  refine ⟨h.field,h.n,h.m,w.degree,w.seeds,h.left,h.right,?_,?_⟩
  · intro β Δ e inc g x hg hx
    exact h.move inc g x ((w.pull inc).original (h.pull inc) g hg) hx
  intro β Δ e inc j x hj hx
  exact h.applyCoeff inc j x hj hx

end Paired

end PassiveView

end Node

end GI.LogSquared.FrameRAM
end
