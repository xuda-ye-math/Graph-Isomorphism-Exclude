module

public import GIMachine.First.Least.Closure
public import GITheory.Group.Blocks.Search

@[expose] public section

/-!
# Closing a relation after adding one ordered pair

A filtered copy of the square presents the inserted relation in
canonical order. Every pass acts simultaneously on all pairs and
uses the generator list together with its inverses.
-/

namespace GI.RAM.First.Maximal

open GraphIso GraphIso.Cost Least

variable {var : Ty → Type}

def added (r : var Relation) (p q : var Pair) : Code var .bool :=
  .bind (.op1 .fst q) fun i =>
  .bind (.op1 .snd q) fun j =>
  .bind (hit i j p) fun eq =>
  .bind (member r i j) fun old =>
  .op2 .or eq old

def seed (sq r : var Relation) (p : var Pair) : Code var Relation :=
  select sq (added r p)

def complete (sq : var Relation) (ns : var (.list .nat)) (gs : var Ty.gens)
    (r : var Relation) : Code var Relation :=
  .foldList sq r fun s _ => pass sq ns gs s

variable {v w : Ty → Type} {Γ : WfCtx v w}
    {s₁ : v Ty.gens} {s₂ : w Ty.gens} {l₁ r₁ : v Relation} {l₂ r₂ : w Relation}
    {n₁ : v (.list .nat)} {n₂ : w (.list .nat)} {p₁ q₁ : v Pair} {p₂ q₂ : w Pair}

theorem added_wf (hr : ⟨Relation,r₁,r₂⟩ ∈ Γ)
    (hp : ⟨Pair,p₁,p₂⟩ ∈ Γ) (hq : ⟨Pair,q₁,q₂⟩ ∈ Γ) :
    Prog.Wf true Γ (added r₁ p₁ q₁) (added r₂ p₂ q₂) :=
  .bind (.prim _ (.cons hq .nil)) fun _ _ =>
    .bind (.prim _ (.cons (by simp [hq]) .nil)) fun _ _ =>
    .bind (hit_wf (by simp) (by simp) (by simp [hp])) fun _ _ =>
    .bind (member_wf (by simp [hr]) (by simp) (by simp)) fun _ _ =>
    .prim _ (.cons (by simp) (.cons (List.Mem.head _) .nil))

theorem seed_wf (hl : ⟨Relation,l₁,l₂⟩ ∈ Γ) (hr : ⟨Relation,r₁,r₂⟩ ∈ Γ)
    (hp : ⟨Pair,p₁,p₂⟩ ∈ Γ) :
    Prog.Wf true Γ (seed l₁ r₁ p₁) (seed l₂ r₂ p₂) :=
  select_wf hl fun _ he _ _ h => added_wf (he hr) (he hp) h

theorem complete_wf (hl : ⟨Relation,l₁,l₂⟩ ∈ Γ) (hn : ⟨.list .nat,n₁,n₂⟩ ∈ Γ)
    (hs : ⟨Ty.gens,s₁,s₂⟩ ∈ Γ) (hr : ⟨Relation,r₁,r₂⟩ ∈ Γ) :
    Prog.Wf true Γ (complete l₁ n₁ s₁ r₁) (complete l₂ n₂ s₂ r₂) :=
  .foldList hl hr fun _ _ _ _ =>
    pass_wf (by simp [hl]) (by simp [hn]) (by simp [hs]) (List.Mem.head _)

variable {G : Type} [Group G] {n : ℕ} (ρ : RightAction G (Fin n)) (gs : List G)
    (R : Finset (Fin n × Fin n)) (p : Fin n × Fin n)

theorem added_run (q : Fin n × Fin n) :
    Check (added (present R) (pair p) (pair q))
      (decide (q ∈ insert p R)) (readCost n+8) := by
  apply RunsWithin.mono
  case h =>
    unfold added
    run_step (RunsWithin.prim _ _)
    run_step (RunsWithin.prim _ _)
    run_step (hit_run q.1 q.2 p)
    run_step (member_run R q.1 q.2)
    refine RunsWithin.prim_le ?_ le_rfl
    simp [Prim.eval,Finset.mem_insert]
  case hc => simp only [Prim.cost]; omega

def seedCost (n : ℕ) := n*n*(readCost n+8+4)+2

theorem seed_run :
    Check (seed ((square n).map pair) (present R) (pair p))
      (present (insert p R)) (seedCost n) := by
  have h := select_run (a := Pair) (square n) pair (added (present R) (pair p))
    (fun q => decide (q ∈ insert p R)) (fun q _ => added_run R p q)
  rw [square_length] at h
  exact h

theorem clock {α : Type} (xs : List α) (step : Finset α → Finset α)
    (S : Finset α) : xs.foldl (fun s _ => step s) S = GI.Blocks.rounds step S xs.length := by
  induction xs using List.reverseRecOn with
  | nil => rfl
  | append_singleton xs x ih =>
    rw [List.foldl_append,ih,List.foldl_cons,List.foldl_nil,List.length_append,
      List.length_singleton,GI.Blocks.rounds]

def completeCost (n m : ℕ) := n*n*(passCost n m+1)

theorem complete_run :
    Check (complete ((square n).map pair) (List.range n)
      ((Sift.letters gs).map (datum ρ)) (present R))
      (present (GI.Blocks.close ρ (List.finRange n) gs R)) (completeCost n gs.length) := by
  have hr := forward (a := Pair) (b := Relation) (square n) R pair present
    (fun r _ => pass ((square n).map pair) (List.range n) ((Sift.letters gs).map (datum ρ)) r)
    (fun S _ => GI.Blocks.pass ρ (List.finRange n) gs S) (fun S _ _ => pass_run ρ gs S)
  rw [clock,square_length] at hr
  rw [GI.Blocks.close,Fintype.card_prod,Fintype.card_fin]
  exact hr

end GI.RAM.First.Maximal
