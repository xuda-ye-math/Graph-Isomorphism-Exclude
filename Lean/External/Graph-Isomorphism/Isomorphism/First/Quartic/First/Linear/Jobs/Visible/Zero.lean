module

public import GIReduce.Bound.Enumeration.Ordinary.Actions
public import Isomorphism.First.Quartic.First.Linear.Jobs.Visible.Terminal

@[expose] public section

/-!
# Dispatching comparison and probe leaves

The vector service is not called when one of the two vectors is zero.
The comparisons therefore have the empty log in this case. A probe
starts with the identity in the operator algebra.
-/

noncomputable section

namespace GI.Quartic.Large.Linear.Jobs.Visible

open GI.RAM GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
open GI.Faithful.Ordinary.Frame.Enumeration GI.Tasks
open GI.Faithful.Ordinary.Elementary GI.Faithful.Ordinary.Elementary.LinearSolver
open scoped IsMulCommutative GI.Faithful.Layer.Slice

attribute [local instance] Task.typeDecidable Task.typeFintype

variable {d e k fee : ℕ} {j : Internal d} {R : Frame j} {t : Raised.Plan} {hd : 5 ≤ d}

theorem probe_live (L : First R t hd k) (a : L.Label) : ¬(probe L a).trivial := by
  have := Submodule.nontrivial_iff_ne_bot.mpr (GI.FiniteAlgebra.Solvable.part_nonzero a)
  have ne : (1 : (GI.Abelian.Types.component a).operators) ≠ 0 := one_ne_zero
  exact not_or.mpr ⟨ne,ne⟩

variable (I : Inputs R t e hd k (GI.Faithful.Ordinary.Frame.Quartic.fullAttachments R t e)) (P : Plan R t e hd k)
    (f : R.ShortAnswers t.rules) (m : ℕ) (code : Kind → Block)

theorem comparison_zero (L : First R t hd k) (a : L.Label) (x y : L.Vector a)
    (h : L.reached (e := e) (.compare a x y)) (hz : x = 0 ∨ y = 0)
    (price : Jobs.Transport.gate.work (comparison L a x y) + 5 ≤ fee) :
    let z := atFirst L (.compare a x y) h
    Runs P f m z (guarded m code) (L.comparison _ I.vector a x y h (P.recall (.inr z))) fee := by
  dsimp only
  unfold GI.Faithful.Ordinary.Frame.Enumeration.Linear.comparison
  apply terminal
  · rfl
  · exact comparison_word L a x y h
  · intro r
    rfl
  · exact hz
  · exact price

end GI.Quartic.Large.Linear.Jobs.Visible
