module

public import GIMachine.Quartic.Solvable.Inspect.System
public import GIMachine.Quartic.Solvable.Evaluate.Result
public import GIMachine.First.Quartic.Projection.Inflation.Solvable.Restrict

@[expose] public section

/-!
# Conjugating a label by an ambient element

A right action sends the permutation input g to the action by its
inverse. For each spanning vector v the conjugate of T therefore
takes the value g⁻¹(T(g(v))). The resulting evaluations are packed
in the separating coordinates of the restricted algebra.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Solvable

open Formula GI.RAM.Quartic GI.FiniteAlgebra

namespace Frame

variable (F : Frame) (s : List F.N.G) [(listGroup s).Normal]

def movePiece (g : F.N.G) (b : Label (F.restrict s).ops) : Label (F.restrict s).ops :=
  (F.N.action.onLabels (F.N.algebra_normal (listGroup s))).toPerm g b

theorem movePiece_apply (g : F.N.G) (b : Label (F.restrict s).ops) (v : F.N.V) :
    (F.movePiece s g b).val.val v = F.N.action.act g⁻¹ (b.val.val (F.N.action.act g v)) := by
  change F.N.action.onEnd.act g⁻¹ b.val.val v = _
  erw [F.N.action.onEnd_apply,inv_inv]
  rfl

end Frame

namespace Data

variable {α : Type} {Γ : Context α} {F : α → Frame} (h : Data Γ F)

include h

theorem movePiece (s : ∀ i, List (F i).N.G) [∀ i, (listGroup (s i)).Normal]
    (d : Data Γ (fun i => (F i).restrict (s i)))
    (g : ∀ i, (F i).N.G) (hg : Scan.Table Γ (fun i => (F i).act (g i)))
    (b : ∀ i, Label ((F i).restrict (s i)).ops)
    (hb : Word Γ (fun i => Elimination.row ((F i).restrict (s i)).opData.tests (b i).val)) :
    Word Γ (fun i => Elimination.row ((F i).restrict (s i)).opData.tests
      ((F i).movePiece (s i) (g i) (b i)).val) := by
  let U := fun i => (F i).restrict (s i)
  let T := fun i => ((F i).movePiece (s i) (g i) (b i)).val
  let l := fun i => (F i).N.coords.gens
  let n := fun i => (l i).length
  let x := fun z : Σ i, Fin (n i) => (l z.1).get z.2
  let y := fun z : Σ i, Fin (n i) => (F z.1).N.action.act (g z.1) (x z)
  have hi : Scan.Table Γ (fun i => (F i).act (g i)⁻¹) :=
    Word.congr (hg.inv h.degree) (fun i =>
      congrArg (Codec.permutation _).put (map_inv (F i).act (g i)).symm)
  have hx := Elimination.all_rows (p := fun i => (F i).p) (V := fun i => (F i).N.V)
    (cs := fun i => (F i).N.coords.tests) (xs := l) h.width h.basis
  have hy := (h.liftFin n).apply (fun z => g z.1) (hg.liftFin n) x hx
  have hz := (d.liftFin n).opEval (fun z => (b z.1).val) y (hb.liftFin n) hy
  have hw := (h.liftFin n).apply (fun z => (g z.1)⁻¹) (hi.liftFin n)
    (fun z => (b z.1).val.val (y z)) hz
  apply Operators.pack (p := fun i => (U i).p) (G := fun i => (U i).N.G)
    (V := fun i => (U i).N.V) (fun i => (U i).N.action) (fun i => (U i).N.coords) T d.width
  apply Elimination.map_rows (p := fun i => (F i).p) (V := fun i => (F i).N.V)
    (cs := fun i => (F i).N.coords.tests) (l := l) (fun i => (T i).val) h.span
  apply hw.congr
  intro z
  exact congrArg (F z.1).row ((F z.1).movePiece_apply (s z.1) (g z.1) (b z.1) (x z)).symm

end Data
end GI.RAM.First.Quartic.Inflation.Solvable
