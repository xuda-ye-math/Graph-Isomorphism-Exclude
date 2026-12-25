module

public import GIMachine.First.Maximal.Closure

@[expose] public section

/-!
# Testing one candidate for a proper coarsening

A candidate is rejected if the pair is already related or the
closure has the full size of the square. An accepted candidate
retains its computed relation for the next round.
-/

namespace GI.RAM.First.Maximal

open GraphIso GraphIso.Cost Least

variable {var : Ty → Type}

def reject (sq r : var Relation) (p : var Pair) (t : var Relation) : Code var .bool :=
  .bind (.op1 .fst p) fun i =>
  .bind (.op1 .snd p) fun j =>
  .bind (member r i j) fun old =>
  .bind (.op1 .length t) fun a =>
  .bind (.op1 .length sq) fun b =>
  .bind (.op2 .natEq a b) fun full =>
  .op2 .or old full

def trial (sq : var Relation) (ns : var (.list .nat)) (gs : var Ty.gens) (r : var Relation)
    (p : var Pair) : Code var (.option Relation) :=
  .bind (seed sq r p) fun s =>
  .bind (complete sq ns gs s) fun t =>
  .bind (reject sq r p t) fun bad =>
  .ite bad (.op0 .none) (.op1 .some t)

variable {v w : Ty → Type} {Γ : WfCtx v w}
    {s₁ : v Ty.gens} {s₂ : w Ty.gens} {l₁ r₁ t₁ : v Relation} {l₂ r₂ t₂ : w Relation}
    {n₁ : v (.list .nat)} {n₂ : w (.list .nat)} {p₁ : v Pair} {p₂ : w Pair}

theorem reject_wf (hl : ⟨Relation,l₁,l₂⟩ ∈ Γ) (hr : ⟨Relation,r₁,r₂⟩ ∈ Γ)
    (hp : ⟨Pair,p₁,p₂⟩ ∈ Γ) (ht : ⟨Relation,t₁,t₂⟩ ∈ Γ) :
    Prog.Wf true Γ (reject l₁ r₁ p₁ t₁) (reject l₂ r₂ p₂ t₂) := by
  refine .bind (.prim _ (.cons hp .nil)) fun _ _ =>
    .bind (.prim _ (.cons (by simp [hp]) .nil)) fun _ _ =>
    .bind (member_wf (by simp [hr]) (by simp) (by simp)) fun _ _ => ?_
  prog_wf

theorem trial_wf (hl : ⟨Relation,l₁,l₂⟩ ∈ Γ) (hn : ⟨.list .nat,n₁,n₂⟩ ∈ Γ)
    (hs : ⟨Ty.gens,s₁,s₂⟩ ∈ Γ) (hr : ⟨Relation,r₁,r₂⟩ ∈ Γ) (hp : ⟨Pair,p₁,p₂⟩ ∈ Γ) :
    Prog.Wf true Γ (trial l₁ n₁ s₁ r₁ p₁) (trial l₂ n₂ s₂ r₂ p₂) :=
  .bind (seed_wf hl hr hp) fun _ _ =>
    .bind (complete_wf (by simp [hl]) (by simp [hn]) (by simp [hs]) (List.Mem.head _)) fun _ _ =>
    .bind (reject_wf (by simp [hl]) (by simp [hr]) (by simp [hp]) (List.Mem.head _)) fun _ _ =>
      .ite (List.Mem.head _) (.prim _ .nil) (.prim _ (.cons (by simp) .nil))

variable {G : Type} [Group G] {n : ℕ} (ρ : RightAction G (Fin n)) (gs : List G)
    (R : Finset (Fin n × Fin n)) (p : Fin n × Fin n)

def rejectCost (n : ℕ) := readCost n+2*(n*n)+6

theorem reject_run (T : Finset (Fin n × Fin n)) :
    Check (reject ((square n).map pair) (present R) (pair p) (present T))
      (!decide (p ∉ R ∧ T ≠ Finset.univ)) (rejectCost n) := by
  have he : (present T).length = ((square n).map pair).length ↔ T = Finset.univ := by
    rw [present_length,List.length_map,square_length,← T.card_eq_iff_eq_univ,
      Fintype.card_prod,Fintype.card_fin]
  apply RunsWithin.mono
  case h =>
    unfold reject
    run_step (RunsWithin.prim _ _)
    run_step (RunsWithin.prim _ _)
    run_step (member_run R p.1 p.2)
    run_step (RunsWithin.prim _ _)
    run_step (RunsWithin.prim _ _)
    run_step (RunsWithin.prim _ _)
    refine RunsWithin.prim_le ?_ le_rfl
    apply Bool.eq_iff_iff.mpr
    simp only [Prim.eval,Prod.mk.eta,Bool.or_eq_true,decide_eq_true_eq,beq_iff_eq,he,ne_eq,
      Bool.not_eq_eq_eq_not,Bool.not_true,decide_eq_false_iff_not]
    tauto
  case hc =>
    have ht := present_bound T
    simp only [Prim.cost,Args.head_cons,List.length_map,square_length,rejectCost]
    omega

def result (z : Option (Fin n × Fin n)) : (Ty.option Relation).denote :=
  z.map (fun q => present (GI.Blocks.close ρ (List.finRange n) gs (insert q R)))

def good (q : Fin n × Fin n) :=
  decide (q ∉ R ∧ GI.Blocks.close ρ (List.finRange n) gs (insert q R) ≠ Finset.univ)

def trialCost (n m : ℕ) := seedCost n+completeCost n m+rejectCost n+2

theorem trial_run :
    Check (trial ((square n).map pair) (List.range n) ((Sift.letters gs).map (datum ρ))
      (present R) (pair p)) (result ρ gs R (if good ρ gs R p then some p else none))
      (trialCost n gs.length) := by
  apply RunsWithin.mono
  case h =>
    unfold trial
    run_step (seed_run R p)
    run_step (complete_run ρ gs (insert p R))
    run_step (reject_run R p (GI.Blocks.close ρ (List.finRange n) gs (insert p R)))
    unfold good
    split
    · rename_i h
      rw [h,Bool.not_true]
      exact RunsWithin.ite_false (k := 1) (RunsWithin.prim_le rfl le_rfl)
    · rename_i h
      rw [Bool.not_eq_true _ |>.mp h,Bool.not_false]
      exact RunsWithin.ite_true (k := 1) (RunsWithin.prim_le rfl le_rfl)
  case hc => unfold trialCost; omega

end GI.RAM.First.Maximal
