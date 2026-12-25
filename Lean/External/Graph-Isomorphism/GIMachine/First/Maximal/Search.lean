module

public import GIMachine.First.Maximal.Trial

@[expose] public section

/-!
# The ordered maximal partition search

After a successful trial the remaining iterations preserve its exact
result. If no trial succeeds the relation survives unchanged. Both
the inner and outer scans run over the original square.
-/

namespace GI.RAM.First.Maximal

open GraphIso GraphIso.Cost Least

variable {var : Ty → Type}

def step (sq : var Relation) (ns : var (.list .nat)) (gs : var Ty.gens) (r : var Relation)
    (acc : var (.option Relation)) (p : var Pair) : Code var (.option Relation) :=
  .caseOption acc (trial sq ns gs r p) fun _ => .ret acc

def merge (sq : var Relation) (ns : var (.list .nat)) (gs : var Ty.gens)
    (r : var Relation) : Code var Relation :=
  .bind (.op0 .none) fun start =>
  .bind (.foldList sq start (step sq ns gs r)) fun best =>
  .caseOption best (.ret r) fun t => .ret t

def search (sq : var Relation) (ns : var (.list .nat)) (gs : var Ty.gens) : Code var Relation :=
  .bind (.op0 .nil) fun z =>
  .bind (complete sq ns gs z) fun first =>
  .foldList sq first fun r _ => merge sq ns gs r

variable {v w : Ty → Type} {Γ : WfCtx v w}
    {s₁ : v Ty.gens} {s₂ : w Ty.gens} {l₁ r₁ : v Relation} {l₂ r₂ : w Relation}
    {n₁ : v (.list .nat)} {n₂ : w (.list .nat)}

theorem merge_wf (hl : ⟨Relation,l₁,l₂⟩ ∈ Γ) (hn : ⟨.list .nat,n₁,n₂⟩ ∈ Γ)
    (hs : ⟨Ty.gens,s₁,s₂⟩ ∈ Γ) (hr : ⟨Relation,r₁,r₂⟩ ∈ Γ) :
    Prog.Wf true Γ (merge l₁ n₁ s₁ r₁) (merge l₂ n₂ s₂ r₂) :=
  .bind (.prim _ .nil) fun _ _ =>
    .bind (.foldList (by simp [hl]) (List.Mem.head _) fun _ _ _ _ =>
      .caseOption (List.Mem.head _) (trial_wf (by simp [hl]) (by simp [hn])
        (by simp [hs]) (by simp [hr]) (by simp)) (fun _ _ => .ret (by simp))) fun _ _ =>
    .caseOption (List.Mem.head _) (.ret (by simp [hr])) fun _ _ => .ret (List.Mem.head _)

theorem search_wf (hl : ⟨Relation,l₁,l₂⟩ ∈ Γ) (hn : ⟨.list .nat,n₁,n₂⟩ ∈ Γ)
    (hs : ⟨Ty.gens,s₁,s₂⟩ ∈ Γ) :
    Prog.Wf true Γ (search l₁ n₁ s₁) (search l₂ n₂ s₂) :=
  .bind (.prim _ .nil) fun _ _ =>
    .bind (complete_wf (by simp [hl]) (by simp [hn]) (by simp [hs]) (List.Mem.head _)) fun _ _ =>
    .foldList (by simp [hl]) (List.Mem.head _) fun _ _ _ _ =>
      merge_wf (by simp [hl]) (by simp [hn]) (by simp [hs]) (List.Mem.head _)

variable {α : Type} (pred : α → Bool)

def update (a : Option α) (x : α) :=
  match a with
  | some _ => a
  | none => if pred x then some x else none

theorem preserve (xs : List α) (x : α) :
    xs.foldl (update pred) (some x) = some x := by
  induction xs with
  | nil => rfl
  | cons y ys ih => exact ih

theorem first_good (xs : List α) :
    xs.foldl (update pred) none = xs.find? pred := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.foldl_cons,update,List.find?_cons]
    cases pred x with
    | false => exact ih
    | true => exact preserve _ _ _

variable {G : Type} [Group G] {n : ℕ} (ρ : RightAction G (Fin n)) (gs : List G)
    (R : Finset (Fin n × Fin n))

theorem step_run (z : Option (Fin n × Fin n)) (p : Fin n × Fin n) :
    Check (step ((square n).map pair) (List.range n) ((Sift.letters gs).map (datum ρ))
      (present R) (result ρ gs R z) (pair p))
      (result ρ gs R (update (good ρ gs R) z p)) (1+trialCost n gs.length) := by
  cases z with
  | none => exact RunsWithin.caseOption_none (trial_run ρ gs R p)
  | some q =>
    refine RunsWithin.mono (c := 1+0) ?_ (Nat.add_le_add_left (Nat.zero_le _) _)
    exact RunsWithin.caseOption_some (k := 0) (RunsWithin.ret _)

def mergeCost (n m : ℕ) := n*n*(1+trialCost n m+1)+2

theorem merge_run :
    Check (merge ((square n).map pair) (List.range n) ((Sift.letters gs).map (datum ρ))
      (present R)) (present (GI.Blocks.merge ρ (List.finRange n) gs R))
      (mergeCost n gs.length) := by
  have h := forward (a := Pair) (b := .option Relation) (square n) none pair (result ρ gs R)
    (step ((square n).map pair) (List.range n) ((Sift.letters gs).map (datum ρ)) (present R))
    (update (good ρ gs R)) (fun z p _ => step_run ρ gs R z p)
  rw [first_good,square_length] at h
  apply RunsWithin.mono
  case h =>
    unfold merge
    run_step (RunsWithin.prim _ _)
    run_step h
    rw [GI.Blocks.merge]
    change Check (.caseOption (result ρ gs R (GI.Blocks.pick ρ (List.finRange n) gs R))
      (.ret (present R)) (fun t => .ret t)) _ _
    cases GI.Blocks.pick ρ (List.finRange n) gs R with
    | none => exact RunsWithin.caseOption_none (k := 0) (RunsWithin.ret _)
    | some p => exact RunsWithin.caseOption_some (k := 0) (RunsWithin.ret _)
  case hc => simp only [Prim.cost,mergeCost]; omega

def searchCost (n m : ℕ) := 1+completeCost n m+n*n*(mergeCost n m+1)

theorem search_run :
    Check (search ((square n).map pair) (List.range n) ((Sift.letters gs).map (datum ρ)))
      (present (GI.Blocks.search ρ (List.finRange n) gs)) (searchCost n gs.length) := by
  have h := forward (a := Pair) (b := Relation) (square n)
    (GI.Blocks.close ρ (List.finRange n) gs ∅) pair present
    (fun r _ => merge ((square n).map pair) (List.range n) ((Sift.letters gs).map (datum ρ)) r)
    (fun S _ => GI.Blocks.merge ρ (List.finRange n) gs S) (fun S _ _ => merge_run ρ gs S)
  rw [clock,square_length] at h
  rw [GI.Blocks.search,Fintype.card_prod,Fintype.card_fin]
  have init := complete_run ρ gs ∅
  have empty : present (∅ : Finset (Fin n × Fin n)) = [] := by
    simp [present,rows]
  rw [empty] at init
  apply RunsWithin.mono
  case h =>
    unfold search
    run_step (RunsWithin.prim _ _)
    run_step init
    exact h
  case hc => simp only [Prim.cost,searchCost]; omega

end GI.RAM.First.Maximal
