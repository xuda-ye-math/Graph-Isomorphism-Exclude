module

public import GIMachine.First.Lift.Blocks

@[expose] public section

/-!
# Many lifts from a single stabilizer chain

Constructing the table is a separate operation. Each lift inspects
only its first p rows, takes the second block of the resulting
permutation, and returns it next to the supplied first coordinate.
-/

namespace GI.RAM.First.Lift

open Window GraphIso GraphIso.Cost GraphIso.Programs

variable {var : Ty → Type}

def recover (p x : var .nat) (t : var Ty.table) (is : var (.list .nat))
    (wa : var (.array .nat)) (e y : var Ty.perm) : Code var Column :=
  .bind (.foldList is e (Sims.liftBody t wa y)) fun z =>
  .bind (extract p x z) fun b =>
  .op2 .pair y b

theorem recover_wf {v w : Ty → Type} {Γ : WfCtx v w}
    {p₁ x₁ : v .nat} {p₂ x₂ : w .nat} {t₁ : v Ty.table} {t₂ : w Ty.table}
    {i₁ : v (.list .nat)} {i₂ : w (.list .nat)} {a₁ : v (.array .nat)} {a₂ : w (.array .nat)}
    {e₁ y₁ : v Ty.perm} {e₂ y₂ : w Ty.perm}
    (hp : ⟨.nat,p₁,p₂⟩ ∈ Γ) (hx : ⟨.nat,x₁,x₂⟩ ∈ Γ)
    (ht : ⟨Ty.table,t₁,t₂⟩ ∈ Γ) (hi : ⟨.list .nat,i₁,i₂⟩ ∈ Γ)
    (ha : ⟨.array .nat,a₁,a₂⟩ ∈ Γ) (he : ⟨Ty.perm,e₁,e₂⟩ ∈ Γ) (hy : ⟨Ty.perm,y₁,y₂⟩ ∈ Γ) :
    Prog.Wf true Γ (recover p₁ x₁ t₁ i₁ a₁ e₁ y₁) (recover p₂ x₂ t₂ i₂ a₂ e₂ y₂) := by
  refine .bind (.foldList hi he fun _ _ _ _ => ?_) fun _ _ =>
    .bind (extract_wf (by simp [hp]) (by simp [hx]) (List.Mem.head _)) fun _ _ =>
    .prim _ (.cons (by simp [hy]) (.cons (List.Mem.head _) .nil))
  unfold Sims.liftBody permApply permMul mapArray mapList
  prog_wf

variable {p x : ℕ}

def packed (ps : List (Table p × Table x)) := Compact.rows (ps.map (block p x))

def chain (ps : List (Table p × Table x)) :=
  (Sims.tableFor (p+x) (front p x) (packed ps)).1

theorem valid_chain (ps : List (Table p × Table x)) :
    Sims.SlotsValid (p+x) (chain ps) :=
  (Sims.build_spec (Sims.frontBase_base (valid_front p x))
    (Compact.rows_valid _)).1.wf.slotsValid

theorem lift_run (ps : List (Table p × Table x))
    (hi : Set.InjOn Prod.fst (listGroup ps : Set (Table p × Table x)))
    (y : Table p × Table x) (hy : y ∈ listGroup ps) :
    RunsWithin Ctx.empty (base.proc Ty.denote)
      (.foldList (a := .nat) (b := Ty.perm) (List.range p) (PermData.one (p+x))
        (Sims.liftBody (chain ps) (List.range p).toArray (PermData.ofPerm y.1)))
      (PermData.ofPerm (block p x y)) (p*(12*(p+x)+22)) := by
  have valid : Sims.SlotsValid (p+x) (chain ps) := valid_chain ps
  have h := (RunsWithin.foldList_inv (X := Ctx.empty) (body := base.proc Ty.denote)
    (a' := .nat) (b' := Ty.perm)
    (f := Sims.liftBody (chain ps) (List.range p).toArray (PermData.ofPerm y.1))
    (F := Sims.liftStep (chain ps) (List.range p).toArray (PermData.ofPerm y.1))
    (I := fun v : PermData => v.Valid (p+x)) (c := 12*(p+x)+21)
    (List.range p) (PermData.one (p+x))
    (fun cur hcur i _ => ⟨Sims.RunsWithin.liftBody valid _ _ hcur i,by
      unfold Sims.liftStep
      split
      · exact hcur
      · rename_i g hg
        exact hcur.mul (valid hg)⟩) (PermData.valid_one _)).1
  rw [List.length_range] at h
  rw [← lift_exact ps hi y hy,Sims.liftModel,show (front p x).1.length = p from List.length_range]
  exact h

def fee (p x : ℕ) := p*(12*(p+x)+22)+(16*x+11+1)

theorem recover_run (ps : List (Table p × Table x))
    (hi : Set.InjOn Prod.fst (listGroup ps : Set (Table p × Table x)))
    (y : Table p × Table x) (hy : y ∈ listGroup ps) :
    RunsWithin Ctx.empty (base.proc Ty.denote)
      (recover p x (chain ps) (List.range p) (List.range p).toArray
        (PermData.one (p+x)) (PermData.ofPerm y.1))
      (column y) (fee p x) := by
  unfold recover fee
  run_step (lift_run ps hi y hy)
  run_step (extract_run y)
  exact RunsWithin.prim_le rfl le_rfl

theorem recover_list (ps ys : List (Table p × Table x))
    (hi : Set.InjOn Prod.fst (listGroup ps : Set (Table p × Table x)))
    (hy : ∀ y ∈ ys, y ∈ listGroup ps) :
    RunsWithin Ctx.empty (base.proc Ty.denote)
      (mapList (a' := Ty.perm) ((ys.map Prod.fst).map PermData.ofPerm)
        (recover p x (chain ps) (List.range p) (List.range p).toArray (PermData.one (p+x))))
      (columns ys) (ys.length*(fee p x+3)+2) := by
  rw [List.map_map]
  exact encoded_map (a := Ty.perm) ys _ _ column (fun y h => recover_run ps hi y (hy y h))

end GI.RAM.First.Lift
