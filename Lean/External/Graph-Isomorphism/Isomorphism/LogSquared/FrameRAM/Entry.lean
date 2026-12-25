module

public import Isomorphism.LogSquared.FrameRAM.Weights

@[expose] public section

/-! # Expose the remaining recursive cases above the terminal threshold -/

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

theorem solvedSplit {P : α → Prop} [DecidablePred P]
    (hp : Num Γ (fun i => bit (P i)))
    (yes : Solved (Γ.reindex (@Subtype.val α P)) (fun i => a i.val))
    (no : Solved (Γ.reindex (@Subtype.val α (fun i => ¬P i))) (fun i => a i.val)) :
    Solved Γ a := by
  obtain ⟨y,hy,ey⟩ := yes
  obtain ⟨n,hn,en⟩ := no
  let r : ∀ i, Option (GeneratorCoset (a i).H) :=
    fun i => if e : P i then y ⟨i,e⟩ else n ⟨i,e⟩
  refine ⟨r,cases_word hp ?_ ?_,?_⟩
  · exact hy.congr fun i => by simp only [r,dite_eq_left i.property]
  · exact hn.congr fun i => by simp only [r,dite_eq_right i.property]
  intro i
  unfold r
  split
  · next h => exact ey ⟨i,h⟩
  · next h => exact en ⟨i,h⟩

structure Entry (Γ : Formula.Context α) (a : α → Node)
    (l : ∀ i, List (a i).v.P.I) : Prop extends Data Γ a, Weights Γ a l where
  cutoff : Num Γ (fun i => (a i).z.M)
  cap : Num Γ (fun i => 2^(a i).z.M)

variable {l : ∀ i, List (a i).v.P.I}

theorem Entry.pull (h : Entry Γ a l) {β : Type} {Δ : Formula.Context β} {e : β → α}
    (inc : Inclusion Γ Δ e) : Entry Δ (a ∘ e) (fun i => l (e i)) := by
  refine ⟨h.toData.pull inc,⟨⟨fun i => h.full (e i), h.count.weaken inc,?_⟩,
    fun i => h.distinct (e i),?_⟩,
    h.cutoff.weaken inc,h.cap.weaken inc⟩
  · intro γ Ω f j
    exact h.idle (e := e ∘ f) ⟨j.port ∘ inc.port,fun k z =>
      (j.value (inc.port k) z).trans (inc.value k (f z))⟩
  · exact h.weight.pull (Δ := Δ.bindFin fun i => (l (e i)).length)
      (fun z => ⟨e z.1,z.2⟩) (Option.map inc.port)
      (fun j z => by cases j with
        | none => rfl
        | some k => exact inc.value k z.1)

end Node

end GI.LogSquared.FrameRAM
end
