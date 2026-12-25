module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Scalar.Matrices

@[expose] public section

/-!
# The principal cocycle on the source line and its displaced target
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Scalar

open Formula Image GI.Faithful GI.Vector.Affine GI.RAM.Quartic
open GI.Vector.Affine.Frame.Coordinate GI.FiniteAlgebra.Transport Digit

variable {α : Type} {Γ : Context α} {s : α → Line}

private theorem displacements {F : α → Solvable.Frame} (t : Solvable.Data Γ F)
    (v : ∀ i, (F i).N.V) (hv : Word Γ (fun i => (F i).row (v i))) :
    Word Γ (fun i => (F i).rows ((F i).N.gens.map fun g => (F i).N.action.act g (v i) - v i)) := by
  let l := fun i => (F i).N.gens
  let k := fun i => (l i).length
  let g := fun y : Σ i, Fin (k i) => (l y.1).get y.2
  have hg := Atom.Probe.entries (l := l) (f := fun i => (F i).act) t.gens t.degree
  have hy := (t.liftFin k).apply g hg (fun y => v y.1) (hv.liftFin k)
  have he := Elimination.sub_row (Γ := Γ.bindFin k) (p := fun y => (F y.1).p)
    (V := fun y => (F y.1).N.V) (ds := fun y => (F y.1).N.coords.tests)
    (x := fun y => (F y.1).N.action.act (g y) (v y.1)) (y := fun y => v y.1)
    (t.prime.liftFin k) hy (hv.liftFin k)
  exact Elimination.map_rows (p := fun i => (F i).p) (V := fun i => (F i).N.V)
    (cs := fun i => (F i).N.coords.tests) (l := l)
    (fun i j => (F i).N.action.act j (v i) - v i) t.count he

namespace Visible

variable (h : Visible Γ s)
include h

theorem initial : Word Γ (fun i => (s i).frame.row (s i).source) :=
  h.source.congr (fun i => (line_row (s i).M (s i).y.source (s i).source).symm)

theorem final : Word Γ (fun i => (s i).frame.row (s i).goal) := by
  let g := fun i => (s i).b.rep⁻¹
  have inv : Scan.Table Γ (fun i => (s i).u (g i)) := by
    apply Word.congr (h.rep.inv h.data.degree)
    intro i
    simp only [g,map_inv]
  have hi := (h.data.evaluate (fun i => (s i).v.faithful) g inv).1
  apply (Change.on_vector h.data g (fun i => (s i).y.target) hi h.target).congr
  intro i
  exact (line_row (s i).M (s i).y.source (s i).goal).symm

theorem equation : Solvable.Input Γ (fun i => (s i).job) := by
  refine ⟨h.frame,displacements h.frame (fun i => (s i).source) h.initial,?_⟩
  exact Elimination.sub_row (p := fun i => (s i).frame.p) (V := fun i => (s i).frame.N.V)
    (ds := fun i => (s i).frame.N.coords.tests) (x := fun i => (s i).goal)
    (y := fun i => (s i).source) h.frame.prime h.final h.initial

end Visible
end GI.RAM.First.Quartic.Inflation.Affine.Scalar
