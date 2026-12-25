module

public import Isomorphism.LogSquared.ReplayRAM.Cutoff

@[expose] public section

/-! # Identical reply words for a local exit and a recursive call -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Replay
open GI.RAM GI.RAM.First GI.RAM.Driver
open GI.LogSquared.Feedback GI.LogSquared.CoreRAM

namespace Source

variable (A : Source) {k : ℕ}

variable {d : ℕ} (hd : 5 ≤ d) (x : Faithful.Input d)

theorem stop (h : x.degree ≤ A.radius d) :
    (A.fixed.driver d hd).step x =
      .charge (scale d ^ A.base.fee) (.done (A.base.answer x)) := by
  rcases le_or_gt x.degree d with small|large
  · exact (A.branch d hd).small A.base x (by omega) small
  change ((A.branch d hd).driver A.base (by omega)).step x = _
  rw [Expansion.large _ _ _ _ large]
  simp only [branch,ite_eq_left h,Query.substitute]

theorem short_answer (h : x.degree ≤ A.radius d) :
    A.fixed.answers d hd x = A.base.answer x := by
  rw [answers,Faithful.Driver.answer_eq,A.stop hd x h]
  rfl

theorem enter (h : A.radius d < x.degree) :
    (A.fixed.driver d hd).step x =
      ((A.expand d hd).expand x ((show 1 < d by omega).trans ((A.covers d).trans_lt h))
        ((A.covers d).trans_lt h)).substitute
        (handle A.base x ((show 1 < d by omega).trans ((A.covers d).trans_lt h))) := by
  change ((A.branch d hd).driver A.base (by omega)).step x = _
  rw [Expansion.large _ _ _ _ ((A.covers d).trans_lt h)]
  simp only [branch,ite_eq_right h.not_ge]
end Source

end GI.LogSquared.Replay
end
