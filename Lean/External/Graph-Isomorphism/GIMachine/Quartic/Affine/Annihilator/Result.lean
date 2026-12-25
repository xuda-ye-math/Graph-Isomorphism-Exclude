module

public import GIMachine.Quartic.Affine.Operators.Frame
public import GIMachine.Quartic.Elimination.Span
public import GIReduce.Vector.Affine.Principal.Rows

@[expose] public section

/-!
# Testing equality of projective annihilators

Evaluate each operator generator on the input vector. Eliminate with
these values as equations and retain the original operator coordinates.
The resulting rows span the annihilator. Comparing spans permits arbitrary
dependencies and repetitions in the original spanning lists.
-/

namespace GI.RAM.First.Quartic.Inflation.Affine.Annihilator

open Formula Image GI.Faithful GI.Vector.Affine GI.FiniteAlgebra
open GI.RAM.Quartic

variable {α : Type} {Γ : Context α} {p d m : α → ℕ} [∀ a, Fact (p a).Prime]
    {P : α → Type} [∀ a, Fintype (P a)]
    {M : ∀ a, GI.Vector.Affine.Frame.{0,0,0} (p a) (P a) (d a)}
    {u : ∀ a, (M a).G →* Perm (m a)} {x : ∀ a, Job (M a)} (h : Data Γ u x)

include h

theorem evaluations (v : ∀ a, (M a).V)
    (hv : Word Γ (fun a => Elimination.row (M a).coords.tests (v a))) :
    Word Γ (fun a => Elimination.rows (M a).coords.tests
      ((M a).opData.gens.map ((M a).action.evaluate (v a)))) := by
  let n := fun a => (M a).opData.gens.length
  have ht := Elimination.all_rows (p := p) (V := fun a => (M a).action.operators)
    (cs := fun a => (M a).opData.tests) (xs := fun a => (M a).opData.gens) h.opWidth h.opRows
  have hw := (h.liftFin n).opEval (fun z => (M z.1).opData.gens.get z.2)
    (fun z => v z.1) ht (hv.liftFin n)
  exact Elimination.map_rows (p := p) (V := fun a => (M a).V)
    (cs := fun a => (M a).coords.tests) (l := fun a => (M a).opData.gens)
    (fun a => (M a).action.evaluate (v a))
    (Elimination.count (p := p) (V := fun a => (M a).action.operators)
      (cs := fun a => (M a).opData.tests) (xs := fun a => (M a).opData.gens) h.opRows) hw

theorem rows (v : ∀ a, (M a).V)
    (hv : Word Γ (fun a => Elimination.row (M a).coords.tests (v a))) :
    Word Γ (fun a => Elimination.rows (M a).opData.tests ((M a).annRows (v a))) := by
  let f := fun a => Operators.probes (M a).coords.tests ((M a).action.evaluate (v a))
  have hf : Num Γ (fun a => (f a).length) :=
    h.width.congr fun a => by simp only [f,Operators.probes,List.length_map]
  have he : Word Γ (fun a => Elimination.rows (f a) (M a).opData.gens) :=
    (evaluations h v hv).congr fun _ => (Operators.rows_probes _ _ _).symm
  apply (Elimination.kernel_with (p := p) (V := fun a => (M a).action.operators)
    f (fun a => (M a).opData.tests) (fun a => (M a).opData.gens)
    h.prime hf h.opWidth he h.opRows).congr
  intro a
  simp only [f,Elimination.tests,Operators.probes,List.map_map,GI.Vector.Affine.Frame.annRows]
  rfl

theorem equal (v w : ∀ a, (M a).V)
    (hv : Word Γ (fun a => Elimination.row (M a).coords.tests (v a)))
    (hw : Word Γ (fun a => Elimination.row (M a).coords.tests (w a))) :
    Num Γ (fun a => bit ((M a).action.annihilator (v a) = (M a).action.annihilator (w a))) := by
  apply (Elimination.equal_spans (p := p) (V := fun a => (M a).action.operators)
    (fun a => (M a).opData) (fun a => (M a).annRows (v a)) (fun a => (M a).annRows (w a))
    h.prime h.opWidth (rows h v hv) (rows h w hw)).congr
  intro a
  rw [(M a).annRows_spec,(M a).annRows_spec]

end GI.RAM.First.Quartic.Inflation.Affine.Annihilator
