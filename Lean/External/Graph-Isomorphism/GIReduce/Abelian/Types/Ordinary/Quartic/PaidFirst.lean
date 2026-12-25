module

public import GIReduce.Abelian.Types.Ordinary.Quartic.Paid
public import GIReduce.Abelian.Types.Ordinary.Quartic.Assemble

@[expose] public section

/-!
# The local matching step cannot visit any child

Each child consumes at least one unit of fourth power. This proof only
uses the abstract stage allowance, so it also applies to future matching
implementations with the same fragment signature.
-/

noncomputable section

namespace GI.Tasks.Branch

open GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame

universe n i

variable {d : ℕ} {j : Internal d} {R : Frame j} {C : Rules}
    {B : Branch.{n,i,0}} {x : B.Node}
    {go : B.Calls (fun z : R.Request C => z.val.Reply) x}
    {α : Type} {good : α → Prop} {guard : Prop} {work calls : ℕ}

theorem Fragment.visits_zero (a : Fragment go α good guard 0 0 work calls)
    (hg : guard) (f : R.ShortAnswers C) : a.visits f = [] := by
  have h : ((a.visits f).map (fun q => B.mass (B.next x q)^4)).sum ≤ 0 := by
    simpa using a.fourth f hg
  by_contra hn
  apply (not_lt_of_ge h)
  apply List.sum_pos
  · intro z hz
    obtain ⟨q,_,rfl⟩ := List.mem_map.mp hz
    exact pow_pos (lt_of_lt_of_le zero_lt_one (B.positive _)) _
  · simpa using hn

theorem Fragment.pays_zero (a : Fragment go α good guard 0 0 work calls)
    (hg : guard) (f : R.ShortAnswers C) : a.Pays f := by
  intro y hy
  rw [a.visits_zero hg f] at hy
  exact (List.not_mem_nil hy).elim

end GI.Tasks.Branch

namespace GI.Abelian.Preliminary.Cover.Chart

open GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame GI.Tasks

universe u v

variable {H Q I G : Type} [Group H] [Group Q] [Group G]
    [DecidableEq H] [DecidableEq I] {n : ℕ} (C : Chart H Q I n)
    (r : Request H) (M : Lifts C.top r.left) (q : H →* G) (gate : Prop)
    {d : ℕ} {j : Internal d} {R : Frame j} {c : Rules}
    {B : Branch.{u,v,0}} {x : B.Node}
    (go : B.Calls (fun z : R.Request c => z.val.Reply) x)
    (m work calls : ℕ)

variable (first : Test H)

theorem firstOnChart_pays (step : C.FirstStep q gate go work calls first)
    (z : Test H) (f : R.ShortAnswers c) :
    (C.firstOnChart q gate go work calls first step z).Pays f := by
  unfold firstOnChart
  split
  · rename_i hs
    exact fun y hy => (step hs).pays_zero trivial f y hy
  · exact fun _ hy => (List.not_mem_nil hy).elim

end GI.Abelian.Preliminary.Cover.Chart
