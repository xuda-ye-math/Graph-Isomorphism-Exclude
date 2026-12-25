module

public import GIReduce.Bound.LogSquared.Labels.Margin

@[expose] public section

/-!
# One auxiliary question over the same limited channel

The wreath answer is recovered in the joint group, with a short
list for the actual degree of that group even on arbitrary replies.
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Labels
open GI.Bound GI.Faithful GI.Faithful.Ordinary GI.Tables
open GI.Faithful.Ordinary.Table.Local
variable {d w u N t s : ℕ} {j : Internal d} {c : Rules} {F : Frame j}
    {G : Type} [Group G] {R : Numbered d s G} (S : Split R)

variable {S} (h : Margin S F c w u N) (q : Tables.Question d G)
    (hq : q.extra.degree ≤ allowance d N) (fee : ℕ) (f : Inputs F c w u)

def ask : Dialogue F c w u q.Reply :=
  let h' := enough h q.extra hq
  let hl := q.short.trans (width_lower d w)
  .charge fee (.ask (SplitFrame.packet h' q.problem hl)
    (fun y => .done (SplitFrame.decode h' q.problem hl y)))

theorem price :
    (ask h q hq fee).localCost f = fee ∧ ((ask h q hq fee).requests f).length = 1 ∧
    Compact (q.problem.q+q.problem.q*(s+q.extra.degree)) ((ask h q hq fee).run f) :=
  ⟨Nat.add_zero _,rfl,SplitFrame.decode_compact (enough h q.extra hq) q.problem
    (q.short.trans (width_lower d w)) _⟩

theorem good (ok : Checks f (ask h q hq fee)) : q.Good s ((ask h q hq fee).run f) :=
  SplitFrame.decode_good (enough h q.extra hq) q.problem (q.short.trans (width_lower d w)) _
    (ok _ List.mem_cons_self)

end GI.LogSquared.Wide.Labels
end
