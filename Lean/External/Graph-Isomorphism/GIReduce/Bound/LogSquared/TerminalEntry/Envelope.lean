module

public import GIReduce.Bound.LogSquared.OneSided.Measure
public import GIReduce.Bound.LogSquared.TerminalEntry.Gateway

@[expose] public section

/-!
# Both the unsifted input list and a degree successor fit the terminal budget
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.TerminalEntry
open GI.Bound GI.Tasks GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
open GI.Vector.Homogeneous GI.FiniteAlgebra.Transport
open Track GI.Faithful.Ordinary.Frame.Mixed
open GI.Vector.Homogeneous.Relative GI.Faithful.Ordinary.Frame.Quartic.Threshold
variable {d e p u w v l t work calls : ℕ} {j : Internal d} {R : Frame j} {c : Rules}
    [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {N : GI.Vector.Affine.Frame.{0,0} p P d}
    {A : Relative N u w v} {C : Split.Cyclic A.top.ker d u} (S : A.LiftList C)
open Focused

variable (hn : N.Bounds (VectorEntry.size j e)) (hl : required e ≤ l)

include hn hl in
theorem envelope (R : Frame j) (W Q : Monomial) (hw : Early.required e ≤ l)
    (hu : Early.sources e l ≤ t) :
    OneSided.Envelope (presentation N) d (Origin.size j l l) := by
  have hs : (VectorEntry.size j e ^ 6)^2 ≤ Origin.size j l l := by
    rw [VectorEntry.size,Cost.extent,← pow_mul _ _ 10,← pow_mul _ _ 39,
      ← pow_mul _ _ 6,← pow_mul _ _ 2,Origin.size,← mul_pow]
    exact Nat.pow_le_pow_right (Nat.mul_pos (by omega)
      ((by decide : 0 < 16).trans_le j.min_measure)) (hl.trans (Nat.le_add_right _ _))
  refine ⟨j.min_measure.trans (Origin.lower l l j).1,?_,?_,(Early.ready R W Q hw hu).square⟩
  · have h₂ := hn.large.trans (Nat.le_self_pow (by decide : 6 ≠ 0) _)
    apply (Nat.add_le_add_right hn.degree 1).trans
    exact le_trans (by rw [pow_two]; nlinarith only [h₂] : VectorEntry.size j e ^ 6 + 1 ≤
      (VectorEntry.size j e ^ 6)^2) hs
  rw [← pow_mul] at hs
  exact hn.gens.trans hs

end GI.LogSquared.Wide.TerminalEntry
end
