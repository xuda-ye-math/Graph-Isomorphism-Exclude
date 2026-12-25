module

public import GIReduce.Abelian.Preliminary.Quartic.GeneralCenters.Test
public import GIReduce.Abelian.Preliminary.Quartic.Paired.Explicit
public import GIReduce.Bound.Enumeration.Ordinary.Chart.Packed

@[expose] public section

/-!
# Restoring the common-top intersection

Project the representative and every generator by restricting the
numbered permutation to its two blocks. The guard is justified by
the split trace, independently of correctness.
-/

namespace GI.Abelian.Preliminary.GeneralCenters

noncomputable section

open GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame GI.Tasks
open GI.Faithful.Ordinary.Frame.Enumeration

universe i

variable {n t d k : ℕ} {H : Subgroup (Perm n)} {G : Type} [Group G]
    (q : H →* G) (Z : Subgroup G) [Z.Normal]
    {Q : Subgroup (Perm t)} {I : Type} (C : Cover.Chart H Q I n)
    (W : List H) (hw : listGroup W = Z.comap q)
    (L : List H) (y : Test (H × H))
    {j : Internal d} {R : Frame j} {T : Raised.Plan}
    {X : Tariff.Auxiliary.{i}} {node : Mixed.Ticket R k ⊕ X.Job}
    (go : Mixed.Respond R T k X node) {m : ℕ} {gate : Prop}

def enumerationRestore (hd : 5 ≤ d)
    (r : Branch.Fragment go (Tables.Answer (Paired.carrier q Z))
      (fun a => True → (test q Z C W hw y).Correct a) (Ready q Z L y) m 0
      (T.totalWork.eval (Scales.mk d).F j.measure / 3)
      (T.totalCalls.eval (Scales.mk d).P j.measure / 3)) :
    Branch.Fragment go (Tables.Answer (H × H)) (fun a => gate → y.Correct a)
      (Ready q Z L y) m 0 (work T j / 3) (calls T j / 3) := by
  let s := r.price (w := work T j / 3) (c := calls T j / 3)
    (Nat.div_le_div_right (GI.Enumeration.old_eval_le hd _ _)) le_rfl
  exact {
    body := s.body.bind (fun a => .done (a.map (GeneratorCoset.project (Paired.visible q Z))))
    visits := s.visits
    valid := by
      intro f h₀ hf hr _
      simp only [Query.run_bind,Query.run,Paired.visible_eq]
      unfold ValidShort at hf
      simp only [Query.requests_bind,Query.requests,List.append_nil] at hf
      exact decode q Z C W hw L y h₀ _ (s.valid f h₀ hf hr trivial)
    localCost := by
      intro f h₀
      rw [Query.localCost_bind,Query.localCost,add_zero]
      exact s.localCost f h₀
    requests := by
      intro f h₀
      rw [Query.requests_bind,Query.requests,List.append_nil]
      exact s.requests f h₀
    fourth := s.fourth
  }

end

end GI.Abelian.Preliminary.GeneralCenters
