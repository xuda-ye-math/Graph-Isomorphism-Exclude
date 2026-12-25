module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Scalar.Line
public import GIMachine.Quartic.Affine.Change.Action
public import GIMachine.Quartic.Solvable.Evaluate.Result
public import GIMachine.Quartic.Solvable.Evaluate.Affine

@[expose] public section

/-!
# Matrices for the stabilizer on the source line
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Scalar

open Formula Image GI.Faithful GI.Vector.Affine GI.RAM.Quartic
open GI.Vector.Affine.Frame.Coordinate GI.FiniteAlgebra.Transport Digit

namespace Visible

variable {α : Type} {Γ : Context α} {s : α → Line}
variable (h : Visible Γ s)
include h

theorem generators : PermList Γ (fun i => (s i).frame.N.gens.map (s i).act) :=
  Word.congr h.gens fun i => congrArg (Codec.permutation _).list.put (s i).generators_eq.symm

theorem matrix (g : ∀ i, (s i).G)
    (hg : Scan.Table Γ (fun i => (s i).act (g i))) :
    Word Γ (fun i => (s i).frame.rows ((s i).frame.images (g i))) := by
  let f := fun i => (g i).val
  have hw := (h.data.evaluate (fun i => (s i).v.faithful) f hg).1
  let v := fun i => (s i).y.source
  have hr := lineRows h.data v h.source
  exact (Change.on_rows h.data f (fun i => (s i).M.lineRows (v i)) hw hr).congr
    (fun i => ((s i).image_eq (g i)).symm)

theorem matrices : Word Γ (fun i => (s i).frame.matrices) := by
  let l := fun i => (s i).frame.N.gens
  have hn := Atom.Probe.count (l := l) (f := fun i => (s i).act) h.generators
  have ht := Atom.Probe.entries (l := l) (f := fun i => (s i).act)
    h.generators h.data.degree
  have hw := (h.liftFin fun i => (l i).length).matrix (fun y => (l y.1).get y.2) ht
  exact Affine.collect Codec.nat.list.list l (fun i g =>
    ((s i).frame.images g).map (s i).frame.values) hn hw

theorem frame : Solvable.Data Γ (fun i => (s i).frame) := by
  refine ⟨h.data.prime,h.data.degree,?_,?_,?_,h.matrices⟩
  · exact h.data.width.congr fun i => (line_width (s i).M (s i).y.source).symm
  · apply Word.congr h.generators
    intro i
    dsimp only
    rw [(s i).act_eq]
    rfl
  · exact lineBasis h.data (fun i => (s i).y.source) h.source

end Visible
end GI.RAM.First.Quartic.Inflation.Affine.Scalar
