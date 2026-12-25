module

public import GIModel.LogSquared
public import GIMachine.Execution

@[expose] public section

/-!
# From a full word to the charged interpreter on rows

This equivalence holds for each fixed program and each fixed pair of exponents.
The public degree bound is absent from the evaluator.
-/

namespace GI.LogSquared

def Measured (p : RAM.Program) (a b : ℕ) : Prop :=
  ∀ (n : ℕ) (G H : SimpleGraph (Fin n)) (r s : Rows n),
    Presents r G → Presents s H →
    let w := encodeInput r s
    let limit := LogSquaredBudget a b n (actualDegree r s)
    ∃ (c : ℕ) (final : RAM.State) (z : FullReply n),
      RAM.run limit ⟨[p], RAM.State.initial w⟩ = some (c, final) ∧
      w.length + c + (final.reg 1).length ≤ limit ∧
      final.reg 1 = (Codec.fullReply n).put z ∧ FullCorrect G H z

theorem measured_iff (p : RAM.Program) (a b : ℕ) :
    FullBound p a b ↔ Measured p a b := by
  rw [fullBound_iff_rows]
  constructor
  · intro h n G H r s hr hs
    obtain ⟨z,hz,c,t,run,out,cost⟩ := h n G H r s hr hs
    rw [← out] at cost
    exact ⟨c,t,z,run.run_eq _ (by omega),cost,out,hz⟩
  · intro h n G H r s hr hs
    obtain ⟨c,t,z,run,cost,out,hz⟩ := h n G H r s hr hs
    exact ⟨z,hz,c,t,RAM.halts_of_run _ run,out,by rwa [← out]⟩

theorem joint (h : UniformLogSquaredFullGI) :
    ∃ p a b, FullBound p a b ∧ Measured p a b := by
  obtain ⟨p,a,b,hp⟩ := h
  exact ⟨p,a,b,hp,(measured_iff p a b).mp hp⟩

end GI.LogSquared
