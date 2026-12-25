module

public import GIMachine.First.Schreier.Search

@[expose] public section

/-!
# One Schreier correction

Both the fixed point and missing-image cases return the identity
column, exactly as in the logical transversal lookup. The correction
is multiplied on the right, before projection to the faithful column.
-/

namespace GI.RAM.First.Schreier

open Window GraphIso GraphIso.Cost GraphIso.Programs

variable {var : Ty → Type}

def resolve (p x i : var .nat) (rs : var Columns) (g : var Column) : Code var Column :=
  .bind (Orbit.unitPair p x) fun u =>
  .bind (Orbit.image i g) fun j =>
  .bind (.op2 .natEq j i) fun b =>
  .ite b (.ret u)
    (.bind (search i j rs) fun z => .caseOption z (.ret u) fun h => .ret h)

def correction (p x i : var .nat) (rs : var Columns) (r a : var Column) :
    Code var Ty.perm :=
  .bind (Orbit.multiply r a) fun g =>
  .bind (resolve p x i rs g) fun z =>
  .bind (Orbit.invert z) fun zi =>
  .bind (Orbit.multiply g zi) fun h =>
  .op1 .fst h

variable {v w : Ty → Type} {Γ : WfCtx v w}
  {p₁ x₁ i₁ : v .nat} {p₂ x₂ i₂ : w .nat} {s₁ : v Columns} {s₂ : w Columns}
  {r₁ a₁ : v Column} {r₂ a₂ : w Column}

theorem resolve_wf (hp : ⟨.nat,p₁,p₂⟩ ∈ Γ) (hx : ⟨.nat,x₁,x₂⟩ ∈ Γ)
    (hi : ⟨.nat,i₁,i₂⟩ ∈ Γ) (hs : ⟨Columns,s₁,s₂⟩ ∈ Γ) (hr : ⟨Column,r₁,r₂⟩ ∈ Γ) :
    Prog.Wf true Γ (resolve p₁ x₁ i₁ s₁ r₁) (resolve p₂ x₂ i₂ s₂ r₂) := by
  exact .bind (Orbit.unitPair_wf hp hx) fun _ _ =>
    .bind (Orbit.image_wf (by simp [hi]) (by simp [hr])) fun _ _ =>
    .bind (.prim _ (.cons (by simp) (.cons (by simp [hi]) .nil))) fun _ _ =>
    .ite (List.Mem.head _) (.ret (by simp))
      (.bind (search_wf (by simp [hi]) (by simp) (by simp [hs])) fun _ _ =>
        .caseOption (List.Mem.head _) (.ret (by simp)) fun _ _ => .ret (List.Mem.head _))

theorem correction_wf (hp : ⟨.nat,p₁,p₂⟩ ∈ Γ) (hx : ⟨.nat,x₁,x₂⟩ ∈ Γ)
    (hi : ⟨.nat,i₁,i₂⟩ ∈ Γ) (hs : ⟨Columns,s₁,s₂⟩ ∈ Γ)
    (hr : ⟨Column,r₁,r₂⟩ ∈ Γ) (ha : ⟨Column,a₁,a₂⟩ ∈ Γ) :
    Prog.Wf true Γ (correction p₁ x₁ i₁ s₁ r₁ a₁) (correction p₂ x₂ i₂ s₂ r₂ a₂) := by
  exact .bind (Orbit.multiply_wf hr ha) fun _ _ =>
    .bind (resolve_wf (by simp [hp]) (by simp [hx]) (by simp [hi]) (by simp [hs])
      (List.Mem.head _)) fun _ _ =>
    .bind (Orbit.invert_wf (List.Mem.head _)) fun _ _ =>
    .bind (Orbit.multiply_wf (by simp) (List.Mem.head _)) fun _ _ =>
    .prim _ (.cons (List.Mem.head _) .nil)

variable {p x : ℕ}

theorem fallback (z : Option (Table p × Table x)) :
    RunsWithin Ctx.empty (base.proc Ty.denote)
      (.caseOption (a := Column) (z.map column)
        (.ret (column (1 : Table p × Table x))) (fun h => .ret h))
      (column (z.getD 1)) 1 := by
  cases z with
  | none => exact RunsWithin.caseOption_none (k := 0) (RunsWithin.ret _)
  | some g => exact RunsWithin.caseOption_some (k := 0) (RunsWithin.ret _)

theorem resolve_run (i : Fin x) (rs : List (Table p × Table x)) (g : Table p × Table x) :
    RunsWithin Ctx.empty (base.proc Ty.denote)
      (resolve p x i.val (columns rs) (column g))
      (column (Sift.representative (action p x) i rs g))
      (2*p+2*x+8*rs.length+14) := by
  unfold resolve Sift.representative
  apply RunsWithin.mono
  case h =>
    run_step (Orbit.unitPair_run p x)
    run_step (Orbit.image_run i g)
    run_step (RunsWithin.prim_le (eq_test _ _) le_rfl)
    refine RunsWithin.ite (k := 1+8*rs.length+1) ?_
    by_cases h : (action p x).act i g = i
    · rw [ite_eq_left h,decide_eq_true h]
      exact (RunsWithin.ret _).mono (Nat.zero_le _)
    · rw [ite_eq_right h,decide_eq_false h]
      exact RunsWithin.bind (search_run _ _ _) (fallback _)
  case hc => simp only [Prim.cost]; omega

def unitCost (p x m : ℕ) := 26*p+26*x+8*m+86

def project (g : Table p × Table x) : Ty.perm.denote := PermData.ofPerm g.1

theorem correction_run (i : Fin x) (rs : List (Table p × Table x))
    (r a : Table p × Table x) :
    RunsWithin Ctx.empty (base.proc Ty.denote)
      (correction p x i.val (columns rs) (column r) (column a))
      (project (Sift.residual (action p x) i rs (r*a))) (unitCost p x rs.length) := by
  unfold correction
  apply RunsWithin.mono
  case h =>
    run_step (Orbit.multiply_run r a)
    run_step (resolve_run i rs (r*a))
    run_step (Orbit.invert_run _)
    run_step (Orbit.multiply_run _ _)
    exact RunsWithin.prim_le rfl le_rfl
  case hc => simp only [Prim.cost,unitCost]; omega

end GI.RAM.First.Schreier
