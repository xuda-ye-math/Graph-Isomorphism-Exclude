module

public import GIReduce.Bound.Ordinary.Nonprincipal.Ordinary.Quartic.Dispatch
public import GIReduce.Abelian.Types.Ordinary.Quartic.Direct
public import GIReduce.Bound.Ordinary.Enlarge.QuarticTop.Scale

@[expose] public section

/-!
# Packing the ordinary reply on every trace

The center stage sees only a reduced list even if an earlier answer is
invalid. A failed explicit input test can stop before creating a child,
provided the gate implies success of the test.
-/

namespace GI.Abelian.Preliminary.Cover.Chart.Cut

noncomputable section

open GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame GI.Tasks
open GI.Faithful.Ordinary.Frame.Quartic

universe i

variable {n d k : ℕ} {H Q I G : Type} [Group H] [Group Q] [Group G] [DecidableEq H]
    [DecidableEq I] (C : Chart H Q I n) (q : H →* G) (z : Test H)
    (gate guard : Prop) {j : Internal d} {R : Frame j} {T : Raised.Plan}
    {X : Tariff.Auxiliary.{i}} {node : Mixed.Ticket R k ⊕ X.Job}
    (go : Mixed.Respond R T k X node) (m : ℕ)

structure Packed where
  fragment : Branch.Fragment go (Tables.Answer H) (C.gated q gate (.ordinary z)) guard m 0
    (work T j / 3) (calls T j / 3)
  compact : ∀ f, Tables.Compact n (fragment.body.run f)

namespace Packed

variable {C q z gate guard go m}

def wrap (hd : 5 ≤ d)
    (p : Branch.Fragment go (Tables.Answer H) (fun a => gate → z.Correct a) guard m 0
      (T.totalWork.eval (Scales.mk d).F j.measure / 3)
      (T.totalCalls.eval (Scales.mk d).P j.measure / 3)) :
    Packed C q z gate guard go m := by
  let r := p.price (w := work T j / 3) (c := calls T j / 3)
    (Nat.div_le_div_right (GI.Quartic.old_eval_le hd _ _)) le_rfl
  refine ⟨{
    body := r.body.bind (fun a => .done (C.packed a))
    visits := r.visits
    valid := by
      intro f h₀ hf hr h₁
      simp only [Query.run_bind,Query.run]
      unfold ValidShort at hf
      simp only [Query.requests_bind,Query.requests,List.append_nil] at hf
      exact (C.packed_exact _).trans (r.valid f h₀ hf hr h₁)
    localCost := by
      intro f h₀
      rw [Query.localCost_bind,Query.localCost,add_zero]
      exact r.localCost f h₀
    requests := by
      intro f h₀
      rw [Query.requests_bind,Query.requests,List.append_nil]
      exact r.requests f h₀
    fourth := r.fourth
  },?_⟩
  intro f
  simp only [Query.run_bind,Query.run]
  exact C.packed_compact _

def checked (pass : Prop) [Decidable pass] (ok : gate → pass)
    (next : pass → Packed C q z gate guard go m) : Packed C q z gate guard go m :=
  if hp : pass then next hp
  else
    ⟨Branch.Fragment.terminal go (.done none)
       (fun _ _ _ hg => False.elim (hp (ok hg)))
       (fun _ _ => Nat.zero_le _) (fun _ _ => Nat.zero_le _),
     fun _ _ he => by cases he⟩

end Packed

end

end GI.Abelian.Preliminary.Cover.Chart.Cut
