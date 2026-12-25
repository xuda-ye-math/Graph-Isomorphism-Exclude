module

public import Isomorphism.LogSquared.ModuleRAM.OneStep
public import GIMachine.First.Cap.Log

@[expose] public section

/-! # A polynomial simple-submodule program in the original ambient coordinates -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 4500

namespace GI.LogSquared.ModuleTest

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.First.Labels
open GI.Faithful GI.Vector.Affine GI.FiniteAlgebra GI.Service
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic
open scoped _root_.Classical

namespace Positive

variable {α : Type} {Γ : Context α} (z : α → Positive)

theorem readSize (w : Word Γ (fun i => (z i).x.input)) :
    Num Γ (fun i => (z i).size) := by
  have h := Action.read (fun i => (z i).x) w
  have width : Num Γ (fun i => (z i).x.frame.width) :=
    (h.height.iteLe h.width h.width h.height).congr (fun i => (max_def ..).symm)
  exact ((h.prime.add width).add h.count).add (Num.const _ 2)

def result (v : Positive) := (next^[v.x.frame.dimension] v).x.basis

theorem measured : CoreRAM.Polynomial (fun v : Positive => v.x.input) result := by
  apply CoreRAM.polynomial
  intro α Γ e w
  let advance := fun i k => (next^[k] (e i)).x.input
  let D := (Γ.reindex (@Prod.fst α ℕ)).adjoin (fun z => advance z.1 z.2)
  have go : Word D (fun z => advance z.1 (z.2+1)) := by
    apply (step (Γ := D) (fun z => next^[z.2] (e z.1)) (Word.input D none)).congr
    intro z
    simp only [advance, Function.iterate_succ_apply']
  have dim := (Action.read (fun i => (e i).x) w).dimension
  have h := Word.iterate (v := advance) w dim go (Cap.fixed_power (readSize e w) 16)
    (fun i k _ => (e i).small k)
  exact (Action.read (fun i => (next^[(e i).x.frame.dimension] (e i)).x) h).basis

/-- The generator matrices act on the original space. The output rows
span a nonzero invariant submodule with no smaller such submodule, even
in defining characteristic. A subsequent equivariant retraction in the
coprime case is a separate linear system. -/
theorem uniform :
    ∃ (p : RAM.Program) (b : ℕ), ∀ x : Action, Nontrivial x.V →
      ∃ w : Bits, x.Found w ∧ RunsIn p x.input w ((x.input.length+2)^b) := by
  obtain ⟨p,b,h⟩ := measured
  refine ⟨p,b,?_⟩
  intro x n
  let v := Positive.mk x (x.frame.dimension_pos_iff.mpr n)
  exact ⟨v.result,v.succeeds _ le_rfl,h v⟩

end Positive

end GI.LogSquared.ModuleTest
end
