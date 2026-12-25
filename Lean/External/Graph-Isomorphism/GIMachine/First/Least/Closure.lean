module

public import GIMachine.First.Least.Pass

@[expose] public section

/-!
# Computing the closure of one seed

The loop uses the already materialized square as its clock. Its length
is the exact number of rounds in the finite fixed point construction.
-/

namespace GI.RAM.First.Least

open GraphIso GraphIso.Cost

def closure {var : Ty → Type} (sq : var Relation) (ns : var (.list .nat))
    (gs : var Ty.gens) (p : var Pair) : Code var Relation :=
  .bind (.op0 .nil) fun z =>
  .bind (.op2 .cons p z) fun first =>
  .foldList sq first fun r _ => pass sq ns gs r

theorem closure_wf {v w : Ty → Type} {Γ : WfCtx v w}
    {s₁ : v Ty.gens} {s₂ : w Ty.gens} {l₁ : v Relation} {l₂ : w Relation}
    {n₁ : v (.list .nat)} {n₂ : w (.list .nat)} {p₁ : v Pair} {p₂ : w Pair}
    (hl : ⟨Relation,l₁,l₂⟩ ∈ Γ) (hn : ⟨.list .nat,n₁,n₂⟩ ∈ Γ)
    (hs : ⟨Ty.gens,s₁,s₂⟩ ∈ Γ) (hp : ⟨Pair,p₁,p₂⟩ ∈ Γ) :
    Prog.Wf true Γ (closure l₁ n₁ s₁ p₁) (closure l₂ n₂ s₂ p₂) :=
  .bind (.prim _ .nil) fun _ _ =>
    .bind (.prim _ (.cons (by simp [hp]) (.cons (List.Mem.head _) .nil))) fun _ _ =>
    .foldList (by simp [hl]) (List.Mem.head _) fun _ _ _ _ =>
    pass_wf (by simp [hl]) (by simp [hn]) (by simp [hs]) (List.Mem.head _)

variable {G : Type} [Group G] {n : ℕ} (ρ : RightAction G (Fin n)) (gs : List G)
    (p : Fin n × Fin n)

theorem present_singleton : present {p} = [pair p] := by
  have h : (rows {p}).length = 1 := by rw [rows_length,Finset.card_singleton]
  obtain ⟨q,hq⟩ := List.length_eq_one_iff.mp h
  have hm := (mem_rows {p} p).mpr (Finset.mem_singleton_self p)
  rw [hq,List.mem_singleton] at hm
  rw [present,hq,List.map_singleton,hm]

private theorem clock {α : Type} (xs : List α) (step : Finset α → Finset α)
    (R : Finset α) : xs.foldl (fun s _ => step s) R = Blocks.rounds step R xs.length := by
  induction xs using List.reverseRecOn with
  | nil => rfl
  | append_singleton xs x ih =>
    rw [List.foldl_append,ih,List.foldl_cons,List.foldl_nil,List.length_append,
      List.length_singleton,Blocks.rounds]

def closeCost (n m : ℕ) := n*n*(passCost n m+1)+2

theorem closure_run :
    Check (closure ((square n).map pair) (List.range n) ((Sift.letters gs).map (datum ρ)) (pair p))
      (present (Tables.Least.close ρ gs p)) (closeCost n gs.length) := by
  have hr := forward (a := Pair) (b := Relation) (square n) {p} pair present
    (fun r _ => pass ((square n).map pair) (List.range n) ((Sift.letters gs).map (datum ρ)) r)
    (fun R _ => Blocks.pass ρ (List.finRange n) gs R) (fun R _ _ => pass_run ρ gs R)
  rw [clock,square_length,present_singleton] at hr
  rw [Tables.Least.close,Blocks.close,Fintype.card_prod,Fintype.card_fin]
  apply RunsWithin.mono
  case h =>
    unfold closure
    run_step (RunsWithin.prim _ _)
    run_step (RunsWithin.prim _ _)
    exact hr
  case hc => simp only [Prim.cost,closeCost]; omega

end GI.RAM.First.Least
