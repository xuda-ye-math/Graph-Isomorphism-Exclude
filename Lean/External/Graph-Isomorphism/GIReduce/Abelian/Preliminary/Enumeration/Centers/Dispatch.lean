module

public import GIReduce.Abelian.Preliminary.Quartic.Centers.Test
public import GIReduce.Bound.Enumeration.Ordinary.Chart.Packed

@[expose] public section

/-!
# Restoring the answer of a paired ordinary child

The two-block job is valid on every input. Alignment is used only to
prove the answer correct. The unselected branch handles even an unused
center request directly, since its alignment implies exact equality.
-/

namespace GI.Abelian.Preliminary.Centers

noncomputable section

open GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame GI.Tasks
open GI.Faithful.Ordinary.Frame.Enumeration

universe i

variable {n t d k : ℕ} {H : Subgroup (Perm n)} {G : Type} [Group G]
    (q : H →* G) (Z : Subgroup G) [Z.Normal]
    {Q : Subgroup (Perm t)} {I : Type} [DecidableEq I] (C : Cover.Chart H Q I n)
    (W : List H) (hw : listGroup W = Z.comap q)
    (B : List H) (p : GeneratorCoset (H × H))
    (hi : listGroup C.invisible = q.ker) (hb : listGroup B = ⊤)
    {j : Internal d} {R : Frame j} {T : Raised.Plan}
    {X : Tariff.Auxiliary.{i}} {node : Mixed.Ticket R k ⊕ X.Job}
    (go : Mixed.Respond R T k X node) {m : ℕ} {gate : Prop}

def enumerationRestore (hd : 5 ≤ d) (he : C.denotedCenter q = Z)
    (r : Branch.Fragment go (Tables.Answer (Paired.carrier q Z))
      (fun a => True → (test q Z C W hw B p).Correct a) True m 0
      (T.totalWork.eval (Scales.mk d).F j.measure / 3)
      (T.totalCalls.eval (Scales.mk d).P j.measure / 3)) :
    Branch.Fragment go (Tables.Answer (H × H)) (C.gated q gate (.centers p)) True m 0
      (work T j / 3) (calls T j / 3) := by
  let s := r.price (w := work T j / 3) (c := calls T j / 3)
    (Nat.div_le_div_right (GI.Enumeration.old_eval_le hd _ _)) le_rfl
  exact {
    body := s.body.bind (fun a => .done (a.map (GeneratorCoset.project (Paired.read q Z))))
    visits := s.visits
    valid := by
      intro f h₀ hf hr _ ha
      simp only [Query.run_bind,Query.run]
      unfold ValidShort at hf
      simp only [Query.requests_bind,Query.requests,List.append_nil] at hf
      exact decode q Z C W hw B p hi hb _ (s.valid f h₀ hf hr trivial) (he ▸ ha)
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

def enumerationSkip (hs : ¬ C.selected = true) :
    Branch.Fragment go (Tables.Answer (H × H)) (C.gated q gate (.centers p)) True m 0
      (work T j / 3) (calls T j / 3) := by
  refine Branch.Fragment.terminal go (.done (some p)) ?_
    (fun _ _ => Nat.zero_le _) (fun _ _ => Nat.zero_le _)
  intro _ _ _ _ ha
  change Stage.Aligned q (C.denotedCenter q) p at ha
  rw [Cover.Chart.denotedCenter,ite_eq_right hs] at ha
  exact (Set.inter_eq_self_of_subset_left
    (show p.solutions ⊆ (equalPairs q q : Set (H × H)) from
      fun x hx => mul_inv_eq_one.mp (Subgroup.mem_bot.mp (ha x hx)))).symm

end

end GI.Abelian.Preliminary.Centers
