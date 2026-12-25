module

public import Isomorphism.SingleExponential.Auxiliary.Components.Synchronization.SmallRoot.Pencil.Model
public import Isomorphism.SingleExponential.Auxiliary.Components.Synchronization.Arrows.DerivedDeck
public import Isomorphism.SingleExponential.Auxiliary.Components.Synchronization.Arrows.CenterFiber
public import Isomorphism.SingleExponential.Auxiliary.Components.Synchronization.Arrows.PencilSend
public import Isomorphism.SingleExponential.Auxiliary.Components.Synchronization.Arrows.Batch.RuleAnchor
public import Isomorphism.SingleExponential.Auxiliary.Components.Synchronization.SmallRoot.Routes

@[expose] public section

/-!
# Reading the two evaluations at any displayed representative
-/

noncomputable section
set_option autoImplicit false

namespace GI.RAM.Auxiliary.SingleExponential.Components.Part.SemisimpleCase

open GI.Auxiliary.Residue GI.Auxiliary.SingleExponential.Components
open GI.Auxiliary.SingleExponential.Components.Covering
open GI.Auxiliary.SingleExponential.Components.Synchronization
open GI.Auxiliary.SingleExponential.Components.Synchronization.SmallRoot
open GI.Auxiliary.SingleExponential.Operators GI.Position.Batches Module
open Formula First First.Image GI.Faithful GI.RAM.Quartic GI.FiniteAlgebra
open Double First.Quartic.Inflation BasisRAM Ideals Aggregate
open GI.Auxiliary.SingleExponential.Components.Synchronization.SmallRoot.Pencil
open GI.Auxiliary.SingleExponential.Components.Synchronization.Arrows
open GI.Auxiliary.SingleExponential.Components.Synchronization.Tree
open scoped GI.Auxiliary.SingleExponential.Components.Synchronization.Arrows.Fiber
open GI.Auxiliary.SingleExponential.Recursion GI.Auxiliary.SingleExponential.Forest
open Double.Site Double.Site.Prepared
open scoped GI.RAM.Auxiliary.SingleExponential.Double.Job


variable {C : ℕ} {α : Type} {Γ : Context α} {w : α → Site} {r : Hand}
    (x : ∀ i, SemisimpleCase C (w i) r)
    (h : Listed Γ (fun i => (x i).a.q) r (fun i => (x i).E))
    (budget : Num Γ (fun i => 2 ^ (w i).j.degree))

include h in
theorem read_rows :
    Arrows.FiberRead Γ (fun i => (x i).a.q) r (fun i => (x i).E)
      (fun i => (x i).E.c (x i).E.first)
      (fun i => (x i).occurrences.action.stabilizer (x i).base)
      (fun i => centerCount (x i).E) (fun i => (x i).rows) := by
  have y := Arrows.centerFiber h
  refine ⟨y.count,y.row,y.count,?_⟩
  intro β Δ e f g hg
  exact y.action.table f (fun i => (x (e i)).level.includeLabel (g i)) hg

variable (v : CoverRAM.Display Γ (fun i => (x i).a.q.u) (fun i => (x i).occurrences))

include h v in
theorem read_generators :
    PermList Γ (fun i => (x i).generators.map
      ((x i).a.q.u.comp ((x i).occurrences.action.stabilizer (x i).base).subtype)) :=
  (v.shown.movement h.known.degree (fun i => (x i).a.q.gens) (fun i => (x i).a.q.top)
    h.known.labels (fun i => (x i).occurrences.trans)
    (fun i => (x i).base) (fun i => (x i).base) (Num.const Γ 0) (Num.const Γ 0)).2

include h budget v

theorem read_pencil : Arrows.RuleJob.Visible Γ (fun i => (x i).pencil) := by
  have a := Arrows.Pencil.display h (fun i => (x i).linear) (fun i => (x i).radical_eq) budget
  have one : Scan.Table Γ (fun i => (x i).a.q.u 1) :=
    Word.congr (Scan.Table.identity h.known.degree) fun i => by simp only [map_one]
  exact a.target (read_rows x h) (fun i => centerCount_pos (x i).E)
    (fun i => (x i).generators) (fun i => (x i).level.fixes) (fun i => (x i).generated)
    (read_generators x h v) (fun _ => 1) one

omit h budget v in
private def shifted (j : Arrows.RuleJob) (z : j.V) (hz : j.anchor.read z = 1) :
    Arrows.RuleJob where
  __ := j
  P := { j.P with right := z }
  ht2 := hz

omit h budget v in
private theorem coordinates {j : α → Arrows.RuleJob} (z : ∀ i, (j i).V)
    (hz : ∀ i, (j i).anchor.read (z i) = 1)
    (hv : Arrows.RuleJob.Visible Γ (fun i => shifted (j i) (z i) (hz i))) :
    Word Γ (fun i => vector (j i).v (z i)) :=
  hv.target

omit h budget v in
private theorem left_eq {w : Site} (y : SemisimpleCase C w r) (j : y.occurrences.Index) :
    Arrows.Pencil.input y.a.q y.E y.rows y.generators y.level.fixes y.generated y.operators
      (y.rows.sources (y.occurrences.rep j)) =
      shifted y.pencil (y.initial j) (y.read_initial j) := rfl

omit h budget v in
private theorem right_eq {w : Site} (y : SemisimpleCase C w r) (j : y.occurrences.Index) :
    Arrows.Pencil.input y.a.q y.E y.rows y.generators y.level.fixes y.generated y.operators
      (y.rows.targets (y.occurrences.rep j)) =
      shifted y.pencil (y.final j) (y.read_final j) := rfl

theorem evaluations (j : ∀ i, (x i).occurrences.Index)
    (hj : Num Γ (fun i => (j i).val)) :
    Word Γ (fun i => vector (x i).pencil.v ((x i).initial (j i))) ∧
    Word Γ (fun i => vector (x i).pencil.v ((x i).final (j i))) := by
  have a := Arrows.Pencil.display h (fun i => (x i).linear) (fun i => (x i).radical_eq) budget
  have f := read_rows x h
  have u := read_generators x h v
  let t := fun i => (x i).occurrences.rep (j i)
  have ht := v.rep j hj
  have w₁ := a.initial f (fun i => centerCount_pos (x i).E)
    (fun i => (x i).generators) (fun i => (x i).level.fixes) (fun i => (x i).generated)
    u t ht
  have w₂ := a.target f (fun i => centerCount_pos (x i).E)
    (fun i => (x i).generators) (fun i => (x i).level.fixes) (fun i => (x i).generated)
    u t ht
  rw [funext (fun i => left_eq (x i) (j i))] at w₁
  rw [funext (fun i => right_eq (x i) (j i))] at w₂
  exact ⟨coordinates (j := fun i => (x i).pencil) (fun i => (x i).initial (j i))
    (fun i => (x i).read_initial (j i)) w₁,
    coordinates (j := fun i => (x i).pencil) (fun i => (x i).final (j i))
      (fun i => (x i).read_final (j i)) w₂⟩

end GI.RAM.Auxiliary.SingleExponential.Components.Part.SemisimpleCase
