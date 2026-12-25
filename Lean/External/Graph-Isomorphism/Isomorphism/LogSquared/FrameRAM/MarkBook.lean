module

public import Isomorphism.LogSquared.FrameRAM.MarkComparison

@[expose] public section

/-! # Ordered alphabets for testing individual marks and complete frame stabilizers -/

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

open GI.LogSquared.Positions GI.RAM.First.Quartic.LabelScheme
open GI.LogSquared.Wide.Wire.CoordinatePlay.PrefixRead GI.LogSquared.Models
open GI.LogSquared.FrameRAM.Marks

structure Book (v : Node) (l : List v.v.P.I) where
  vec : CoverTable v.axes.Vectors
  dual : CoverTable v.axes.Forms
  pos : v.v.P.I → Fin l.length
  index : ∀ j, l.get (pos j) = j

namespace Book
variable {v : Node} {s : List v.v.P.I} (D : v.Book s)

theorem injective : Function.Injective D.pos := fun i j e =>
  (D.index i).symm.trans ((congrArg s.get e).trans (D.index j))

abbrev stamp := Roster.stamp D.vec D.dual

variable {l : ∀ i, List (a i).v.P.I} {b : ∀ i, (a i).Book (l i)}

structure Read (Γ : Formula.Context α) {a : α → Node} {l : ∀ i, List (a i).v.P.I}
    (b : ∀ i, (a i).Book (l i)) : Prop where
  primal : Num Γ (fun i => (b i).vec.rows.length)
  dual : Num Γ (fun i => (b i).dual.rows.length)
  vector : ∀ {β : Type} {Δ : Formula.Context β} {e : β → α}, Inclusion Γ Δ e →
    ∀ y : ∀ i, (a (e i)).axes.Vectors, Num Δ (fun i => Roster.rank (b (e i)).vec (y i)) →
    Num Δ (fun i => ((b (e i)).pos (y i).1).val)
  form : ∀ {β : Type} {Δ : Formula.Context β} {e : β → α}, Inclusion Γ Δ e →
    ∀ y : ∀ i, (a (e i)).axes.Forms, Num Δ (fun i => Roster.rank (b (e i)).dual (y i)) →
    Num Δ (fun i => ((b (e i)).pos (y i).1).val)
  fixed : ∀ {β : Type} {Δ : Formula.Context β} {e : β → α}, Inclusion Γ Δ e →
    ∀ (x : ∀ i, (a (e i)).axes.Frame) (g : ∀ i, (a (e i)).H),
    Word Δ (fun i => (b (e i)).stamp (x i)) → Scan.Table Δ (fun i => (a (e i)).act (g i)) →
    Num Δ (fun i => bit (g i ∈ (a (e i)).axes.row (x i)))

theorem Read.pull (h : Read Γ b) {β : Type} {Δ : Formula.Context β} {e : β → α}
    (inc : Inclusion Γ Δ e) : Read Δ (fun i => b (e i)) := by
  refine ⟨h.primal.weaken inc,h.dual.weaken inc,?_,?_,?_⟩
  all_goals intro γ Ω f j
  all_goals have c : Inclusion Γ Ω (e ∘ f) := ⟨j.port ∘ inc.port,fun k i =>
    (j.value (inc.port k) i).trans (inc.value k (f i))⟩
  · exact h.vector c
  · exact h.form c
  · exact h.fixed c

end Book

end Node

end GI.LogSquared.FrameRAM
end
