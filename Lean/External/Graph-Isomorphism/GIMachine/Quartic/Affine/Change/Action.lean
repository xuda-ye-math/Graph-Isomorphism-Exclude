module

public import GIMachine.Quartic.Solvable.Evaluate.AffineInterface
public import GIMachine.Quartic.Affine.Operators.Eval
public import GIReduce.Vector.Affine.Descent.Residual
public import GITheory.Algebra.Finite.Solvable.Conjugation

@[expose] public section

/-!
# Evaluating an action on the new spanning rows

The parent tensor records images of the old spanning rows. Evaluation
on a new row is a linear solve in the old coordinates. The target of
the residual problem also requires subtraction and inverse transport.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Change

open GI.Faithful GI.Vector.Affine GI.FiniteAlgebra GI.RAM.Formula
open GI.RAM.Quartic

variable {α : Type} {Γ : Context α} {p d m : α → ℕ} [∀ a, Fact (p a).Prime]
    {P : α → Type} [∀ a, Fintype (P a)]
    {M : ∀ a, GI.Vector.Affine.Frame.{0,0,0} (p a) (P a) (d a)}
    {u : ∀ a, (M a).G →* Perm (m a)} {x : ∀ a, Job (M a)}

theorem on_vector (h : Data Γ u x) (g : ∀ a, (M a).G) (v : ∀ a, (M a).V)
    (hg : Word Γ (fun a => imageWord (M a) (g a)))
    (hv : Word Γ (fun a => Elimination.row (M a).coords.tests (v a))) :
    Word Γ (fun a => Elimination.row (M a).coords.tests ((M a).action.act (g a) (v a))) :=
  Operators.eval (p := p) (V := fun a => (M a).V) (W := fun a => (M a).V)
    (fun a => (M a).coords) (fun a => (M a).coords.tests)
    (fun a => (M a).action.act (g a)) v h.prime h.width h.width h.basis hg hv

set_option maxHeartbeats 520000 in
theorem on_rows (h : Data Γ u x) (g : ∀ a, (M a).G) (rs : ∀ a, List (M a).V)
    (hg : Word Γ (fun a => imageWord (M a) (g a)))
    (hrs : Word Γ (fun a => Elimination.rows (M a).coords.tests (rs a))) :
    Word Γ (fun a => Elimination.rows (M a).coords.tests ((rs a).map ((M a).action.act (g a)))) := by
  let n := fun a => (rs a).length
  have each := on_vector (h.liftFin n) (fun z => g z.1) (fun z => (rs z.1).get z.2)
    (hg.liftFin n) (Elimination.all_rows (cs := fun a => (M a).coords.tests) (xs := rs) h.width hrs)
  exact Elimination.map_rows (p := p) (V := fun a => (M a).V)
    (cs := fun a => (M a).coords.tests) (l := rs) (fun a => (M a).action.act (g a))
    (Elimination.count hrs) each

theorem offset_given (h : Data Γ u x) (g : ∀ a, (M a).G)
    (hv : Word Γ (fun a => Elimination.row (M a).coords.tests ((x a).f (g a))))
    (hi : Word Γ (fun a => imageWord (M a) (g a))) :
    Word Γ (fun a => Elimination.row (M a).coords.tests ((x a).offset (g a))) :=
  Operators.inverse (p := p) (V := fun a => (M a).V) (W := fun a => (M a).V)
    (fun a => (M a).coords) (fun a => (M a).coords)
    (fun a => (M a).action.equiv (g a)) (fun a => (x a).target - (x a).f (g a))
    h.prime h.width h.width h.basis hi (Elimination.sub_row h.prime h.target hv)

theorem offset (E : Evaluates) (h : Data Γ u x) (hu : ∀ a, Function.Injective (u a))
    (g : ∀ a, (M a).G) (hg : Scan.Table Γ (fun a => u a (g a))) :
    Word Γ (fun a => Elimination.row (M a).coords.tests ((x a).offset (g a))) := by
  obtain ⟨hi,hv⟩ := E (M := M) h hu g hg
  exact offset_given h g hv hi

end GI.RAM.First.Quartic.Inflation.Affine.Change
