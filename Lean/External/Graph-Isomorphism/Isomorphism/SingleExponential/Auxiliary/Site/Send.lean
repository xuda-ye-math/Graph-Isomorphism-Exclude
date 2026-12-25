module

public import Isomorphism.SingleExponential.Auxiliary.Site.Retain

@[expose] public section

/-!
# Sending a projected comparison

Compress the faithful-domain list, then recover the masks of those
exact retained generators on the original letters. Only these ordered
entries are lifted into the new matrix table.
-/

noncomputable section

namespace GI.RAM.Auxiliary.SingleExponential.Double.Site

open Formula First First.Image GI.Faithful GI.RAM.Quartic
open GI.Auxiliary.SingleExponential GI.FiniteAlgebra Module MulOpposite
open GI.Auxiliary.SingleExponential.Recursion GI.Auxiliary.SingleExponential.Model
open GI.Position.Batches GI.Auxiliary.Projection BasisRAM
open scoped GI.RAM.Auxiliary.SingleExponential.Double.Job

open First.Quartic.Inflation Affine.Mixed First.Quartic.LabelScheme
open Adaptive TreeWire

namespace Question.Visible

variable {α β : Type} {Γ : Formula.Context α} {Δ : Formula.Context β} {w : α → Site}
    {q : ∀ i, (w i).Question} (h : Question.Visible Γ w q)
include h

theorem reindex (f : β → α) : Question.Visible (Γ.reindex f)
    (fun i => w (f i)) (fun i => q (f i)) :=
  ⟨h.input.reindex f,Shown.reindex h.chosen f,Shown.reindex h.rest f,
    h.table.reindex f,h.data.reindex f,h.coeff.reindex f,h.target.reindex f⟩

theorem degree : Num Γ (fun i => (q i).job.degree) :=
  Site.Visible.child_degree h.chosen

theorem budget : Num Γ (fun i => 2 ^ (q i).job.degree) := by
  apply (Cap.capped h.input.display.budget h.degree).congr
  intro i
  apply min_eq_right
  apply Nat.pow_le_pow_right (by decide : 0 < 2)
  have le : 4 * (q i).job.degree ≤ 3 * (w i).j.degree := (q i).probe.smaller
  omega

theorem all_labels :
    PermList Γ (fun i => (q i).job.q.gens.map (q i).job.u) :=
  h.input.projected h.chosen

theorem labels : PermList Γ (fun i => (q i).job.listed.map (q i).job.u) := by
  apply Word.congr (h.all_labels.compressed h.degree)
  intro i
  exact congrArg (Codec.permutation (q i).job.degree).list.put
    (Window.compress_map (q i).job.u (q i).job.faithful (q i).job.read.D.correct
      groupMember_spec _)

theorem lifted :
    PermList Γ (fun i => (q i).job.listed.map (extended (q i).display (q i).mask)) :=
  (h.input.recode h.chosen).list (fun i => (q i).job.listed) h.labels

theorem lifts : Word Γ (fun i => (q i).job.lifts) := by
  let l : ∀ i, List ((q i).display.parts.block (q i).mask) := fun i => (q i).job.listed
  let f := fun i => ⇑(extended (q i).display (q i).mask)
  let m := fun i => (l i).length
  have hm := Atom.Probe.count (l := l) (f := f) h.lifted
  have hg := Atom.Probe.entries (l := l) (f := f) h.lifted h.input.display.degree
  let g := fun z : Σ i, Fin (m i) => (l z.1).get z.2
  have x := h.input.liftFin m
  have v := x.action (fun z => (g z).val) hg
  apply series_word (f := fun i j => (q i).job.lift ((l i).get j)) hm
  exact (x.space.unpack _ v).congr fun z => ((q z.1).lifted (g z)).symm

theorem read : Double.Read Γ (fun i => (q i).job) := by
  refine ⟨h.input.space.prime,Num.const _ 1,?_,?_,?_,h.table,h.data,?_,?_,h.labels,h.lifts⟩
  · exact (Word.const _ (Codec.nat.list.list.list.put [[[1]]])).congr
      fun i => (Base.prime_table (p := (w i).j.p)).symm
  · exact h.input.source.congr fun i => (singleton_vector (w i).j.b (w i).source).symm
  · exact h.target.congr fun i => (singleton_vector (w i).j.b (q i).target).symm
  · exact sub_table (C := fun i => (q i).E) h.input.space h.coeff.coeff
  · exact sub_data (C := fun i => (q i).E) h.input.space h.coeff.coeff

end Question.Visible

end GI.RAM.Auxiliary.SingleExponential.Double.Site
