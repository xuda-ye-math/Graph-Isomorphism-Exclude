module

public import Isomorphism.LogSquared.FrameRAM.Node

@[expose] public section

/-! # Specify the charged linear and group data at a frame node -/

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

structure Data (Γ : Formula.Context α) (a : α → Node) : Prop where
  field : Nonunit.Visible Γ (fun i => (a i).B.field)
  n : Num Γ (fun i => (a i).B.n)
  m : Num Γ (fun i => (a i).B.m)
  degree : Num Γ (fun i => (a i).degree)
  seeds : PermList Γ (fun i => (a i).seeds.map (a i).act)
  left : Word Γ (fun i => (a i).put (a i).left)
  right : Word Γ (fun i => (a i).put (a i).right)
  move : ∀ {β : Type} {Δ : Formula.Context β} {e : β → α}, Inclusion Γ Δ e →
    ∀ (g : ∀ i, (a (e i)).H) (x : ∀ i, (a (e i)).V),
      Scan.Table Δ (fun i => (a (e i)).act (g i)) →
      Word Δ (fun i => (a (e i)).put (x i)) →
      Word Δ (fun i => (a (e i)).put ((a (e i)).operator (g i) (x i)))
  applyCoeff : ∀ {β : Type} {Δ : Formula.Context β} {e : β → α}, Inclusion Γ Δ e →
    ∀ (j : ∀ i, Fin (a (e i)).B.m) (x : ∀ i, (a (e i)).V),
      Num Δ (fun i => (j i).val) → Word Δ (fun i => (a (e i)).put (x i)) →
      Word Δ (fun i => (a (e i)).put ((a (e i)).coefficient (j i) (x i)))

def Solved (Γ : Formula.Context α) (a : α → Node) : Prop :=
  ∃ r : ∀ i, Option (GeneratorCoset (a i).H),
    Word Γ (fun i => (a i).output (r i)) ∧ ∀ i, answers (r i) = (a i).solutions

namespace Data
variable (h : Data Γ a)
include h

theorem pull {β : Type} {Δ : Formula.Context β} {e : β → α}
    (inc : Inclusion Γ Δ e) : Data Δ (a ∘ e) := by
  refine ⟨h.field.weaken inc,h.n.weaken inc,h.m.weaken inc,h.degree.weaken inc,
    h.seeds.weaken inc,h.left.weaken inc,h.right.weaken inc,?_,?_⟩
  · intro γ Ω f j
    exact h.move (e := e ∘ f) ⟨j.port ∘ inc.port,fun k z =>
      (j.value (inc.port k) z).trans (inc.value k (f z))⟩
  intro γ Ω f j
  exact h.applyCoeff (e := e ∘ f) ⟨j.port ∘ inc.port,fun k z =>
    (j.value (inc.port k) z).trans (inc.value k (f z))⟩

theorem dimension : Num Γ (fun i => (a i).v.d) :=
  (h.field.size.mul h.n).congr fun i => (a i).dimension

theorem scalar : ScalarSpace Γ (fun i => (a i).B.field) (fun i => (a i).tape) :=
  (Wide.Wire.CoordinatePlay.TowerReduction.direct (fun i => (a i).B.space) h.field h.n).space

end Data

end Node

end GI.LogSquared.FrameRAM
end
