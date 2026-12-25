module

public import GIE.Vectors.Visible

@[expose] public section

/-! # Polynomial access to the selected minimal rows -/

noncomputable section
namespace GIE.Vectors.Query

open GI GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image
open GI.RAM.First.Labels GI.RAM.First.Quartic.Inflation GI.RAM.Quartic
open GI.FiniteAlgebra GI.LogSquared.ModuleTest GIE.Machine

variable {α : Type} {Γ : Context α} {z : α → Query}

/-- Expose the word transformation inside GI's Positive.measured before
compiling it to a standalone program. -/
theorem minimal_word (e : α → Positive) (w : Word Γ (fun i => (e i).x.input)) :
    Word Γ (fun i => (e i).result) := by
  let advance := fun i k => (Positive.next^[k] (e i)).x.input
  let D := (Γ.reindex (@Prod.fst α ℕ)).adjoin (fun z => advance z.1 z.2)
  have go : Word D (fun z => advance z.1 (z.2+1)) := by
    apply (Positive.step (Γ := D) (fun z => Positive.next^[z.2] (e z.1))
      (Word.input D none)).congr
    intro z
    simp only [advance, Function.iterate_succ_apply']
  have dim := (Action.read (fun i => (e i).x) w).dimension
  have h := Word.iterate (v := advance) w dim go (Cap.fixed_power (Positive.readSize e w) 16)
    (fun i k _ => (e i).small k)
  exact (Action.read (fun i => (Positive.next^[(e i).x.frame.dimension] (e i)).x) h).basis

namespace Read
variable (h : Read Γ z) (r : ∀ i, (z i).Screen) (hr : Word Γ (fun i => (r i).code))
include h hr

theorem nonempty : Num Γ (fun i => bit ((r i).U ≠ ⊥)) := by
  have n : Num Γ (fun i => (r i).level) :=
    Elimination.dimension (xs := fun i => (r i).rows) (fun i => (z i).N.coords)
      h.data.prime h.data.width hr
  exact (bit_not (bit_isZero n)).congr fun i =>
    congrArg bit (propext (not_congr (r i).zero))

theorem blank : Word Γ (fun i => (r i).restricted.input) := by
  have w := h.restriction r hr
  have b : Affine.Data Γ (M := fun i => (r i).restricted.frame)
      (fun i => (r i).restricted.blank)
      (fun i => Affine.Principal.zeroJob (r i).restricted.frame) := by
    refine ⟨w.prime,Num.const _ 0,w.width,?_,w.basis,w.offsets,w.actions,w.target⟩
    exact Atom.Probe.mapTables (l := fun i => (z i).N.gens)
      (fun _ _ => 1) h.data.count (Scan.Table.identity (Num.const _ 0))
  exact b.write

theorem focus (u : ∀ i, (r i).U ≠ ⊥) : Word Γ (fun i => ((r i).focus (u i)).code) :=
  (minimal_word (fun i => (r i).active (u i)) (h.blank r hr)).congr
    fun i => ((r i).obtainRows (u i)).choose_spec.1

end Read

end GIE.Vectors.Query
