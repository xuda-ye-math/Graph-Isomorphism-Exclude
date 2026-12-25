module

public import GIReduce.LogSquared.Positions.TreePassiveBranch

@[expose] public section

/-!
# All actual terminal groups inherit the passive bound and have affordable index
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Passive
open GI.FiniteAlgebra GI.FiniteAlgebra.Transport Module FrameTree Discrepancy

open GI.Service
variable {p : ℕ} [Fact p.Prime] {Y : Type} [Fintype Y] [DecidableEq Y] {z : Limits}

variable {E : Envelope Y} (main : CFSG) (S : Supply p Y z E)
    (v : Instance p Y z) (h : E.Allows v) (s : 0 < v.d → S.State v)

theorem on_branch : (descendTree main S v h s).OnBranch v := by
  induction v,h,s using descendTree.induct S with
  | case1 v h s hp D ih =>
    rw [descendTree.eq_1,dite_eq_left hp]
    exact D.on_branch v main _ hp _ ih
  | case2 v h s hp =>
    rw [descendTree.eq_1,dite_eq_right hp]
    exact fun _ he => False.elim (List.not_mem_nil he)

theorem terminal_event (w : Instance p Y z) (g : w.q.H)
    (he : Event.terminal w g ∈ (descendTree main S v h s).log.events) :
    E.Allows w ∧ w.active ≤ z.M ∧
      g ∈ leafTails (label w.q.incl) w.q.seeds.entries w.P.u ∧
      (leafTails (label w.q.incl) w.q.seeds.entries w.P.u).length ≤ 2^z.M ∧
      (terminalGroup (label w.q.incl)).index ≤ 2^z.M := by
  obtain ⟨_,hd,hn,hi⟩ := (descendTree main S v h s).visits _ he
  have hb := on_branch main S v h s _ he
  exact ⟨⟨hd.trans h.1,hn.trans h.2.1,hi.trans h.2.2⟩,hb.1,hb.2,w.enumeration hb.1⟩

end Passive

end Mixed
end GI.LogSquared.Positions
end

