module

public import GIMachine.Quartic.Affine.Nonunit.Cut
public import GIMachine.Quartic.Affine.Nonunit.Run
public import GIMachine.First.Quartic.Projection.Inflation.Affine.Decision

@[expose] public section

/-!
# Semisimple branch of the affine cut selector

The optional commutant row produced by nonunit search controls the
decision bit. In the singular case the selected row determines the
exact echelon rows of the proper cut.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine

open Formula GI.Faithful GI.Vector.Affine GI.RAM.Quartic
open GI.FiniteAlgebra (Coordinates)

section

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    (M : GI.Vector.Affine.Frame.{0,0,0} p P d)

def semisimpleWire : Option (M.action.commutant M.opBasis) → Bits
  | none => [false]
  | some T => true :: Elimination.rows M.coords.tests
      (GI.FiniteAlgebra.echelon (M.coords.nullRows T.val) M.coords.tests)

set_option maxHeartbeats 800000 in
theorem semisimple_eq [Nontrivial M.V] (hn : 0 < M.dimension)
    (hr : Ring.jacobson M.action.operators = ⊥) :
    decision M (M.fromSemisimple hn hr) =
      semisimpleWire M (Nonunit.out (GI.FiniteAlgebra.Nonunit.run M.commutantBasis)) := by
  unfold GI.Vector.Affine.Frame.fromSemisimple
  dsimp only
  generalize hz : GI.FiniteAlgebra.Nonunit.run M.commutantBasis = z
  refine Eq.trans ?_ (congrArg (fun w => semisimpleWire M (Nonunit.out w)) hz.symm)
  cases z <;> rfl

end

namespace Data

variable {α : Type} {Γ : Context α} {p d m : α → ℕ} [∀ a, Fact (p a).Prime]
    {P : α → Type} [∀ a, Fintype (P a)]
    {M : ∀ a, GI.Vector.Affine.Frame.{0,0,0} (p a) (P a) (d a)}
    {u : ∀ a, (M a).G →* Perm (m a)} {x : ∀ a, Job (M a)} (h : Data Γ u x)

include h

theorem semisimpleWord (z : ∀ a, Option ((M a).action.commutant (M a).opBasis))
    (hz : Word Γ (fun a => Elimination.result
      (Coordinates.fromBasis (M a).commutantBasis).tests (z a))) :
    Word Γ (fun a => semisimpleWire (M a) (z a)) := by
  apply Nonunit.by_result (p := p) (V := fun a => (M a).action.commutant (M a).opBasis)
    (cs := fun a => (Coordinates.fromBasis (M a).commutantBasis).tests) z hz
  · intro β f he
    apply (Word.const _ [false]).congr
    intro y
    rw [he y]
    rfl
  · intro β f T he ht
    apply ((Word.const _ [true]).append ((h.reindex f).kernelCut T ht)).congr
    intro y
    rw [he y]
    rfl

theorem fromSemisimple (tw : Nonunit.Twist) (hn : ∀ a, 0 < (M a).dimension)
    (hr : ∀ a, Ring.jacobson (M a).action.operators = ⊥) :
    Word Γ (fun a => decision (M a) ((M a).fromSemisimple (hn a) (hr a))) := by
  let _ : ∀ a, Nontrivial (M a).V := fun a => (M a).dimension_pos_iff.mp (hn a)
  have hw := h.commutantBasis.run tw
  exact (h.semisimpleWord _ hw).congr fun a => (semisimple_eq (M a) (hn a) (hr a)).symm

end Data
end GI.RAM.First.Quartic.Inflation.Affine
