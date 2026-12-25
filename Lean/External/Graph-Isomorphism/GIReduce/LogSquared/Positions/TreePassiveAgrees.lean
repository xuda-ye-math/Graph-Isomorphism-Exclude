module

public import GIReduce.LogSquared.Positions.TreePassiveFrameRun

@[expose] public section

/-!
# Transfer the trace and all recorded charges to the restricted implementation
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Passive
open GI.FiniteAlgebra GI.FiniteAlgebra.Transport Module FrameTree Discrepancy

open GI.Service
variable {p : ℕ} [Fact p.Prime] {Y : Type} [Fintype Y] [DecidableEq Y] {z : Limits}

variable {E : Envelope Y} (main : CFSG) (S : Inputs p Y z E)
    (v : Instance p Y z) (h : E.Allows v) (s : 0 < v.d → S.State v)

theorem frameRun_spec :
    ∃ (T : Supply p Y z E) (t : 0 < v.d → T.State v),
      frameRun main S v h s = descendTree main T v h t := by
  have hx : ∀ w he hp x, ∃ b, (S.boundary w he hp x).Extends w (S.setup w he hp x) b :=
    fun w he hp x => (S.boundary w he hp x).extension _ _
  choose b hb using hx
  let T : Supply p Y z E := ⟨S.State,S.setup,b,S.descend⟩
  refine ⟨T,s,?_⟩
  induction v,h,s using frameRun.induct S with
  | case1 v h s hp D ih =>
    rw [frameRun.eq_1,descendTree.eq_1,dite_eq_left hp,dite_eq_left hp]
    dsimp only
    rw [Setup.exactRun_eq _ _ _ _ _ _ _ (hb v h hp (s hp))]
    apply congrArg (D.combine v main (b v h hp (s hp)) hp)
    funext j hd hr
    exact ih j hd hr
  | case2 v h s hp =>
    rw [frameRun.eq_1,descendTree.eq_1,dite_eq_right hp,dite_eq_right hp]

theorem frameRun_branch : (frameRun main S v h s).OnBranch v := by
  obtain ⟨T,t,he⟩ := frameRun_spec main S v h s
  rw [he]
  exact on_branch main T v h t

end Passive

end Mixed
end GI.LogSquared.Positions
end

