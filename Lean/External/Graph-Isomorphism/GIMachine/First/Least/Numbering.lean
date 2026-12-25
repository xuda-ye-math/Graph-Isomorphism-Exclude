module

public import GIMachine.First.Least.Classes

@[expose] public section

/-!
# Reading the exact parent labels

For a fixed point the backward counter resets to zero at every
representative of its class. Otherwise it advances by one. This
computes the first index of the class code in the retained list.
-/

namespace GI.RAM.First.Least

open GraphIso GraphIso.Cost Tables.BlockIndex

variable {var : Ty → Type}

def countStep (rel : var Relation) (x acc y : var .nat) : Code var .nat :=
  .bind (member rel y x) fun eq =>
    .ite eq (.op0 (.natLit 0)) (.bind (.op0 (.natLit 1)) fun one => .op2 .add acc one)

def locate (rel : var Relation) (ys : var (.list .nat)) (x : var .nat) : Code var .nat :=
  .bind (.op0 (.natLit 0)) fun z => backward ys z (countStep rel x)

def numbering (n : var .nat) (ns : var (.list .nat)) (rel : var Relation) : Code var Output :=
  .bind (classes rel ns) fun ys =>
  .bind (.op1 .length ys) fun m =>
  .bind (Lift.series n (locate rel ys)) fun arr =>
  .op2 .pair m arr

variable {v w : Ty → Type} {Γ : WfCtx v w}
    {n₁ : v .nat} {n₂ : w .nat} {s₁ : v (.list .nat)} {s₂ : w (.list .nat)}
    {l₁ : v Relation} {l₂ : w Relation}

theorem locate_wf (hl : ⟨Relation,l₁,l₂⟩ ∈ Γ) (hs : ⟨.list .nat,s₁,s₂⟩ ∈ Γ)
    (hn : ⟨.nat,n₁,n₂⟩ ∈ Γ) : Prog.Wf true Γ (locate l₁ s₁ n₁) (locate l₂ s₂ n₂) :=
  .bind (.prim _ .nil) fun _ _ =>
    backward_wf (by simp [hs]) (List.Mem.head _) fun _ he _ _ _ _ ha hy =>
      .bind (member_wf (he (by simp [hl])) hy (he (by simp [hn]))) fun _ _ =>
      .ite (List.Mem.head _) (.prim _ .nil)
        (.bind (.prim _ .nil) fun _ _ =>
          .prim _ (.cons (by simp [ha]) (.cons (List.Mem.head _) .nil)))

theorem numbering_wf (hn : ⟨.nat,n₁,n₂⟩ ∈ Γ) (hs : ⟨.list .nat,s₁,s₂⟩ ∈ Γ)
    (hl : ⟨Relation,l₁,l₂⟩ ∈ Γ) :
    Prog.Wf true Γ (numbering n₁ s₁ l₁) (numbering n₂ s₂ l₂) :=
  .bind (classes_wf hl hs) fun _ _ =>
    .bind (.prim _ (.cons (List.Mem.head _) .nil)) fun _ _ =>
    .bind (Lift.series_wf (by simp [hn]) (fun _ he _ _ hx =>
      locate_wf (he (by simp [hl])) (he (by simp)) hx)) fun _ _ =>
    .prim _ (.cons (by simp) (.cons (List.Mem.head _) .nil))

variable {n : ℕ} (r : Setoid (Fin n)) [DecidableRel r.r] (R : Finset (Fin n × Fin n))
    (he : ∀ x y, (x,y) ∈ R ↔ r x y)

def rank (x : Fin n) (ys : List (Fin n)) := (ys.map (code r)).idxOf (code r x)

include he in
theorem countStep_run (x y : Fin n) (ys : List (Fin n)) :
    Check (countStep (present R) x.val (rank r x ys) y.val) (rank r x (y::ys)) (readCost n+3) := by
  refine RunsWithin.bind (member_run R y x) ?_
  have hc := (he y x).trans (code_eq r y x).symm
  simp only [rank,List.map_cons]
  by_cases h : (y,x) ∈ R
  · rw [decide_eq_true h,List.idxOf_cons_eq _ (hc.mp h)]
    exact (RunsWithin.ite_true (k := 1) (RunsWithin.prim_le rfl le_rfl)).mono (by decide)
  · rw [decide_eq_false h,List.idxOf_cons_ne _ (mt hc.mpr h)]
    refine RunsWithin.ite_false (k := 2) ?_
    exact RunsWithin.bind_le (RunsWithin.prim _ _) (RunsWithin.prim_le rfl le_rfl) le_rfl

def locateCost (n : ℕ) := n*(readCost n+5)+2

include he in
theorem locate_run (x : Fin n) :
    Check (locate (present R) ((leaders r).map Fin.val) x.val) (index r x).val (locateCost n) := by
  have hr := backward_run (a := .nat) (b := .nat) (leaders r) Fin.val
    (countStep (present R) x.val) (rank r x)
    (fun y _ ys _ => countStep_run r R he x y ys) (leaders_bound r)
  have ht : rank r x (leaders r) = (index r x).val := by
    rw [rank,leaders_codes]
    rfl
  rw [ht] at hr
  refine RunsWithin.bind_le (RunsWithin.prim _ _) hr ?_
  have h := Nat.mul_le_mul_right (readCost n+5) (leaders_bound r)
  simp only [Prim.cost,locateCost,Nat.mul_add] at h ⊢
  omega

def numberCost (n : ℕ) := distinctCost n+(n+1)+(n*(locateCost n+5)+4)+1

include he in
theorem numbering_run :
    Check (numbering n (List.range n) (present R))
      (count r,Array.ofFn fun x => (index r x).val) (numberCost n) := by
  have hm : ((leaders r).map Fin.val).length = count r :=
    (List.length_map _).trans (leaders_length r)
  have hv := Lift.series_run (b := .nat) n (locate (present R) ((leaders r).map Fin.val))
    (fun x => (index r x).val) (locate_run r R he)
  apply RunsWithin.mono
  case h =>
    unfold numbering
    run_step (classes_run r R he)
    run_step (RunsWithin.prim_le hm le_rfl)
    run_step hv
    exact RunsWithin.prim_le rfl le_rfl
  case hc =>
    have h := leaders_bound r
    simp only [Prim.cost,Args.head_cons,List.length_map,numberCost]
    omega

end GI.RAM.First.Least
