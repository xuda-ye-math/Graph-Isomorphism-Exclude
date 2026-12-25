module

public import GIMachine.First.Least.Pairs

@[expose] public section

/-!
# Recovering the exact order of the distinct block codes

A backward scan retains a point exactly when the retained suffix has
no equivalent point. This implements the last-occurrence convention
of List.dedup without storing the finite sets of class members.
-/

namespace GI.RAM.First.Least

open GraphIso GraphIso.Cost GraphIso.Programs Tables.BlockIndex

variable {var : Ty → Type}

def fresh (rel : var Relation) (ys : var (.list .nat)) (x : var .nat) :
    Code var (.list .nat) :=
  .bind (anyList ys (member rel x)) fun seen =>
  .ite seen (.ret ys) (.op2 .cons x ys)

def classes (rel : var Relation) (xs : var (.list .nat)) : Code var (.list .nat) :=
  .bind (.op0 .nil) fun z => backward xs z (fresh rel)

theorem classes_wf {v w : Ty → Type} {Γ : WfCtx v w}
    {s₁ : v (.list .nat)} {s₂ : w (.list .nat)} {l₁ : v Relation} {l₂ : w Relation}
    (hl : ⟨Relation,l₁,l₂⟩ ∈ Γ) (hs : ⟨.list .nat,s₁,s₂⟩ ∈ Γ) :
    Prog.Wf true Γ (classes l₁ s₁) (classes l₂ s₂) :=
  .bind (.prim _ .nil) fun _ _ =>
    backward_wf (by simp [hs]) (List.Mem.head _) fun _ he _ _ _ _ hy hx =>
      .bind (wf_anyList hy (fun _ he' _ _ hz =>
        member_wf (he' (he (by simp [hl]))) (he' hx) hz)) fun _ _ =>
      .ite (List.Mem.head _) (.ret (by simp [hy]))
        (.prim _ (.cons (by simp [hx]) (.cons (by simp [hy]) .nil)))

variable {n : ℕ} (r : Setoid (Fin n)) [DecidableRel r.r]

def retain : List (Fin n) → List (Fin n)
  | [] => []
  | x::xs =>
    let ys := retain xs
    if code r x ∈ ys.map (code r) then ys else x::ys

theorem retain_codes (xs : List (Fin n)) :
    (retain r xs).map (code r) = (xs.map (code r)).dedup := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [retain]
    rw [List.map_cons,List.dedup_cons',← ih]
    split <;> rfl

theorem retain_length (xs : List (Fin n)) : (retain r xs).length ≤ xs.length := by
  induction xs with
  | nil => exact le_rfl
  | cons x xs ih =>
    simp only [retain,List.length_cons]
    split
    · omega
    · rw [List.length_cons]; omega

def leaders := retain r (List.finRange n)

theorem leaders_codes : (leaders r).map (code r) = distinct r :=
  retain_codes r _

theorem leaders_length : (leaders r).length = count r :=
  (List.length_map (f := code r)).symm.trans (congrArg List.length (leaders_codes r))

theorem leaders_bound : (leaders r).length ≤ n := by
  exact (retain_length r (List.finRange n)).trans List.length_finRange.le

variable (R : Finset (Fin n × Fin n)) (he : ∀ x y, (x,y) ∈ R ↔ r x y)

include he in
theorem seen_run (x : Fin n) (ys : List (Fin n)) :
    Check (anyList (a' := .nat) (ys.map Fin.val) (member (present R) x.val))
      (decide (code r x ∈ ys.map (code r))) (ys.length*(readCost n+2)+1) := by
  have hr := any_run (a := .nat) ys Fin.val (member (present R) x.val)
    (fun y => decide ((x,y) ∈ R)) (fun y _ => member_run R x y)
  refine hr.of_eq ?_
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true,decide_eq_true_eq,List.mem_map,he]
  exact exists_congr fun y =>
    and_congr_right fun _ => (code_eq r x y).symm.trans eq_comm

def distinctCost (n : ℕ) := n*(n*(readCost n+2)+5)+2

include he in
theorem classes_run :
    Check (classes (present R) (List.range n)) ((leaders r).map Fin.val) (distinctCost n) := by
  rw [← points]
  refine RunsWithin.bind_le (c₂ := n*(n*(readCost n+2)+5)+1) (RunsWithin.prim _ _) ?_
    (by simp only [Prim.cost,distinctCost]; omega)
  have hr := backward_run (a := .nat) (b := .list .nat)
    (c := n*(readCost n+2)+3) (m := n) (List.finRange n) Fin.val (fresh (present R))
    (fun ys => (retain r ys).map Fin.val) (by
      intro x _ ys hy
      refine RunsWithin.bind_le (c₂ := 2) (seen_run r R he x (retain r ys)) ?_ ?_
      · rw [retain]
        by_cases h : code r x ∈ (retain r ys).map (code r)
        · rw [decide_eq_true h,ite_eq_left h]
          exact (RunsWithin.ite_true (RunsWithin.ret _)).mono (by decide)
        · rw [decide_eq_false h,ite_eq_right h]
          exact RunsWithin.ite_false (RunsWithin.prim_le rfl le_rfl)
      · have t := Nat.mul_le_mul_right (readCost n+2) ((retain_length r ys).trans hy.le)
        omega) List.length_finRange.le
  rw [List.length_finRange] at hr
  exact hr

end GI.RAM.First.Least
