module

public import Isomorphism.Quartic.Affine.Digit.Stabilizer
public import GIMachine.Quartic.Affine.Digit.Line
public import GIMachine.Quartic.Solvable.Evaluate.Result

@[expose] public section

/-!
# The scalar affine call on the selected line

The scalar generator acts by its local transporter. Sending the
matrix rows back to the child coordinates only forgets the proof of
line membership. The offsets are the transformed source minus the
source, with the same subtraction applied to the target.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Digit

open Formula Image GI.Faithful GI.RAM.Quartic

variable {α : Type} {Γ : Context α} {i : ℕ}

namespace Witness

variable (z : Witness i)

abbrev lineJob (y : z.w.Line) : Solvable.Job := ⟨z.lineFrame,z.w.equation y⟩

theorem image_eq (g : z.w.L) : z.lineFrame.rows (z.lineFrame.images g) =
    Elimination.rows z.r.child.coords.tests
      ((z.r.child.lineRows z.w.x).map (z.r.child.action.act (z.w.route g))) := by
  change Elimination.rows (z.r.child.lineData z.w.x).tests
    ((z.r.child.lineData z.w.x).gens.map (z.w.scalar.act g)) = _
  rw [line_rows,← line_gens]
  simp only [List.map_map]
  rfl

end Witness

namespace Marked

variable {z : α → Witness i} (h : Marked Γ z)
include h

theorem lineAction (g : ∀ a, (z a).w.L)
    (hg : Scan.Table Γ (fun a => (z a).lineAct (g a))) :
    Word Γ (fun a => (z a).lineFrame.rows ((z a).lineFrame.images (g a))) := by
  let f := fun a => (z a).w.route (g a)
  have hu := Induced.route h.basic.parent (fun a => (z a).view) h.basic.recorded
    (fun a => (z a).w.i) h.index (fun a => (g a).val.val) hg
  have t := h.basic.recorded.child
  have act := (t.evaluate (fun a => (z a).view.faithful.comp (z a).r.faithful) f hu).1
  have rs := lineRows t (fun a => (z a).w.x) h.x
  exact (Change.on_rows t f (fun a => (z a).r.child.lineRows (z a).w.x) act rs).congr
    fun a => ((z a).image_eq (g a)).symm

theorem lineMatrices : Word Γ (fun a => (z a).lineFrame.matrices) := by
  let l := fun a => (z a).w.frame.gens
  have hn := Atom.Probe.count (l := l) (f := fun a => (z a).lineAct) h.lineGenerators
  have ht := Atom.Probe.entries (l := l) (f := fun a => (z a).lineAct)
    h.lineGenerators h.basic.parent.degree
  have hw := (h.liftFin fun a => (l a).length).lineAction (fun y => (l y.1).get y.2) ht
  exact Affine.collect Codec.nat.list.list l (fun a g =>
    ((z a).lineFrame.images g).map (z a).lineFrame.values) hn hw

theorem lineData : Solvable.Data Γ (fun a => (z a).lineFrame) := by
  refine ⟨h.basic.parent.prime,h.basic.parent.degree,?_,?_,?_,h.lineMatrices⟩
  · exact h.basic.recorded.child.width.congr fun a => (line_width (z a).r.child (z a).w.x).symm
  · apply Word.congr h.lineGenerators
    intro a
    dsimp only
    rw [(z a).lineAct_eq]
    rfl
  · exact lineBasis h.basic.recorded.child (fun a => (z a).w.x) h.x

theorem source : Word Γ (fun a => (z a).lineFrame.row (z a).w.source) :=
  h.x.congr fun a => (line_row (z a).r.child (z a).w.x (z a).w.source).symm

set_option maxHeartbeats 580000 in
theorem lineOffsets : Word Γ (fun a => (z a).lineFrame.rows
    ((z a).w.frame.gens.map fun g => (z a).w.scalar.act g (z a).w.source - (z a).w.source)) := by
  let F := fun a => (z a).lineFrame
  let l := fun a => (F a).N.gens
  let k := fun a => (l a).length
  let g := fun y : Σ a, Fin (k a) => (l y.1).get y.2
  let v : ∀ a, (F a).N.V := fun a => (z a).w.source
  have t := h.lineData
  have hg := Atom.Probe.entries (l := l) (f := fun a => (F a).act) t.gens t.degree
  have hv := h.source.liftFin k
  have hy := (t.liftFin k).apply g hg (fun y => v y.1) hv
  have he := Elimination.sub_row (Γ := Γ.bindFin k) (p := fun y => (F y.1).p)
    (V := fun y => (F y.1).N.V) (ds := fun y => (F y.1).N.coords.tests)
    (x := fun y => (F y.1).N.action.act (g y) (v y.1)) (y := fun y => v y.1)
    (t.prime.liftFin k) hy hv
  exact Elimination.map_rows (p := fun a => (F a).p) (V := fun a => (F a).N.V)
    (cs := fun a => (F a).N.coords.tests) (l := l)
    (fun a j => (F a).N.action.act j (v a) - v a) t.count he

theorem equation (y : ∀ a, (z a).w.Line)
    (hy : Word Γ (fun a => (z a).lineFrame.row (y a))) :
    Solvable.Input Γ (fun a => (z a).lineJob (y a)) := by
  refine ⟨h.lineData,h.lineOffsets,?_⟩
  exact Elimination.sub_row (p := fun a => (z a).p) (V := fun a => (z a).w.Line)
    (ds := fun a => (z a).w.frame.coords.tests) (x := y) (y := fun a => (z a).w.source)
    h.basic.parent.prime hy h.source

end Marked
end GI.RAM.First.Quartic.Inflation.Affine.Digit
