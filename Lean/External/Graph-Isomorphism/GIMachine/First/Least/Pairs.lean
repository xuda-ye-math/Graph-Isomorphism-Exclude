module

public import GIMachine.First.Least.Fold

@[expose] public section

/-!
# Enumerating and testing ordered pairs

Rows are traversed in the same order as the product of two finite
ranges. Filtering equal entries therefore gives the precise seed order.
A relation contains one entry per true ordered pair.
-/

namespace GI.RAM.First.Least

open GraphIso GraphIso.Cost GraphIso.Programs

variable {n : ℕ} {var : Ty → Type}

def product (xs : var (.list .nat)) : Code var Relation :=
  .bind (.op0 .nil) fun z =>
  backward xs z fun acc x =>
    .bind (mapList xs fun y => .op2 .pair x y) fun ys =>
    .op2 .append ys acc

def enumerate (n : var .nat) : Code var Relation :=
  .bind (.op1 .range n) product

def hit (i j : var .nat) (p : var Pair) : Code var .bool :=
  .bind (.op1 .fst p) fun u =>
  .bind (.op1 .snd p) fun v =>
  .bind (.op2 .natEq i u) fun hi =>
  .bind (.op2 .natEq j v) fun hj =>
  .op2 .and hi hj

def member (r : var Relation) (i j : var .nat) : Code var .bool :=
  anyList r (hit i j)

def unequal (p : var Pair) : Code var .bool :=
  .bind (.op1 .fst p) fun x =>
  .bind (.op1 .snd p) fun y =>
  .bind (.op2 .natEq x y) fun eq =>
  .op1 .not eq

variable {v w : Ty → Type} {Γ : WfCtx v w} {i₁ j₁ : v .nat} {i₂ j₂ : w .nat}
    {r₁ : v Relation} {r₂ : w Relation} {p₁ : v Pair} {p₂ : w Pair}

theorem enumerate_wf (hn : ⟨.nat,i₁,i₂⟩ ∈ Γ) :
    Prog.Wf true Γ (enumerate i₁) (enumerate i₂) := by
  refine .bind (.prim _ (.cons hn .nil)) fun _ _ =>
    .bind (.prim _ .nil) fun _ _ =>
    backward_wf (by simp) (List.Mem.head _) fun _ he _ _ _ _ ha hx => ?_
  exact .bind (wf_mapList (he (by simp)) (fun _ he' _ _ hy =>
    .prim _ (.cons (he' hx) (.cons hy .nil)))) fun _ _ =>
    .prim _ (.cons (List.Mem.head _) (.cons (by simp [ha]) .nil))

theorem hit_wf (hi : ⟨.nat,i₁,i₂⟩ ∈ Γ) (hj : ⟨.nat,j₁,j₂⟩ ∈ Γ) (hp : ⟨Pair,p₁,p₂⟩ ∈ Γ) :
    Prog.Wf true Γ (hit i₁ j₁ p₁) (hit i₂ j₂ p₂) := by
  unfold hit
  prog_wf

theorem member_wf (hr : ⟨Relation,r₁,r₂⟩ ∈ Γ)
    (hi : ⟨.nat,i₁,i₂⟩ ∈ Γ) (hj : ⟨.nat,j₁,j₂⟩ ∈ Γ) :
    Prog.Wf true Γ (member r₁ i₁ j₁) (member r₂ i₂ j₂) :=
  wf_anyList hr (fun _ he _ _ hp => hit_wf (he hi) (he hj) hp)

theorem unequal_wf (hp : ⟨Pair,p₁,p₂⟩ ∈ Γ) :
    Prog.Wf true Γ (unequal p₁) (unequal p₂) := by
  unfold unequal
  prog_wf

theorem points (n : ℕ) : (List.finRange n).map Fin.val = List.range n := by
  apply List.ext_getElem (by simp)
  intros
  simp

theorem product_run (xs : List (Fin n)) :
    Check (product (xs.map Fin.val)) ((xs.product xs).map pair)
      (xs.length*(5*xs.length+5)+2) := by
  refine RunsWithin.bind_le (c₂ := xs.length*(5*xs.length+5)+1) (RunsWithin.prim _ _) ?_
    (by simp only [Prim.cost]; omega)
  refine backward_run (a := .nat) (b := Relation) (c := 5*xs.length+3) xs Fin.val
    (fun acc x => .bind (mapList (xs.map Fin.val) fun y => .op2 .pair x y) fun ys =>
      .op2 .append ys acc)
    (fun zs => (zs.product xs).map pair) ?_ le_rfl
  intro x _ zs _
  have hr := Lift.encoded_map (a := .nat) (b := Pair) (c := 1) xs Fin.val
    (fun y => .op2 .pair x.val y) (fun y => pair (x,y))
    (fun _ _ => RunsWithin.prim_le rfl le_rfl)
  refine RunsWithin.bind_le hr (RunsWithin.prim_le ?_ le_rfl) ?_
  · simp [Prim.eval,List.product,List.map_map,Function.comp_def]
  · simp only [Prim.cost,Args.head_cons,List.length_map]; omega

def gridCost (n : ℕ) := n*(5*n+6)+3

theorem enumerate_run (n : ℕ) :
    Check (enumerate n) ((square n).map pair) (gridCost n) := by
  have h := product_run (List.finRange n)
  rw [points,List.length_finRange] at h
  refine RunsWithin.bind_le (RunsWithin.prim _ _) h ?_
  simp only [Prim.cost,Args.head_cons,gridCost,Nat.mul_add]
  omega

theorem hit_run (i j : Fin n) (p : Fin n × Fin n) :
    Check (hit i.val j.val (pair p)) (decide ((i,j) = p)) 5 := by
  apply RunsWithin.mono
  case h =>
    unfold hit
    run_step (RunsWithin.prim _ _)
    run_step (RunsWithin.prim _ _)
    run_step (RunsWithin.prim _ _)
    run_step (RunsWithin.prim _ _)
    refine RunsWithin.prim_le ?_ le_rfl
    apply Bool.eq_iff_iff.mpr
    simp [Prim.eval,pair,Prod.ext_iff,Fin.ext_iff]
  case hc => exact le_rfl

def readCost (n : ℕ) := n*n*7+1

theorem member_run (R : Finset (Fin n × Fin n)) (i j : Fin n) :
    Check (member (present R) i.val j.val) (decide ((i,j) ∈ R)) (readCost n) := by
  have h := any_run (a := Pair) (rows R) pair (hit i.val j.val)
    (fun p => decide ((i,j) = p)) (fun p _ => hit_run i j p)
  refine (h.of_eq ?_).mono ?_
  · apply Bool.eq_iff_iff.mpr
    simp [List.any_eq_true,mem_rows]
  · exact Nat.add_le_add_right (Nat.mul_le_mul_right 7 (rows_bound R)) 1

theorem unequal_run (p : Fin n × Fin n) :
    Check (unequal (pair p)) (decide (p.1 ≠ p.2)) 4 := by
  apply RunsWithin.mono
  case h =>
    unfold unequal
    run_step (RunsWithin.prim _ _)
    run_step (RunsWithin.prim _ _)
    run_step (RunsWithin.prim _ _)
    refine RunsWithin.prim_le ?_ le_rfl
    apply Bool.eq_iff_iff.mpr
    simp [Prim.eval,pair,Fin.ext_iff]
  case hc => exact le_rfl

theorem seeds_run (n : ℕ) :
    Check (select ((square n).map pair) unequal) ((Tables.Least.seeds n).map pair) (n*n*8+2) := by
  have h := select_run (a := Pair) (square n) pair unequal (fun p => decide (p.1 ≠ p.2))
    (fun p _ => unequal_run p)
  rw [square_length] at h
  exact h

end GI.RAM.First.Least
