module

public import GIMachine.Window.Compact.Membership

@[expose] public section

/-!
# A charged fold implementing the canonical compression

A bound on the total number of input and accumulator rows is an
inductive invariant. No property of a guessed output list is used
to bound the membership calls.
-/

namespace GI.RAM.Window.Compact

open GraphIso GraphIso.Cost GraphIso.Sims GraphIso.Programs

variable {n : ℕ}

theorem runs_fold (ps acc : List (Table n)) (m : ℕ) (hm : ps.length + acc.length ≤ m) :
    RunsWithin Ctx.empty (base.proc Ty.denote)
      (.foldList (a := Ty.perm) (b := Ty.gens) (rows ps) (rows acc) (step n)) (rows (ps.foldl retain acc))
      (ps.length * (allowance n m + 3)) := by
  induction ps generalizing acc with
  | nil =>
    rw [List.length_nil,Nat.zero_mul,List.foldl_nil]
    exact RunsWithin.foldList_nil
  | cons p ps ih =>
    rw [List.length_cons] at hm
    have hl := retain_length acc p
    have hu := runs_step acc p (by omega : acc.length ≤ m)
    have hv := ih (retain acc p) (by omega)
    have hr := RunsWithin.foldList_cons (a' := Ty.perm) (b' := Ty.gens)
      (f := step n) hu hv
    rw [List.length_cons,Nat.succ_mul,List.foldl_cons]
    exact hr.mono (by omega)

theorem fold_eq (ps : List (Table n)) :
    ps.reverse.foldl retain [] = compressGenerators ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    rw [List.reverse_cons,List.foldl_append,ih,List.foldl_cons,List.foldl_nil]
    rfl

theorem runs_scan (ps : List (Table n)) :
    RunsWithin Ctx.empty (base.proc Ty.denote)
      (.foldList (a := Ty.perm) (b := Ty.gens) (rows ps).reverse [] (step n)) (rows (compressGenerators ps))
      (ps.length * (allowance n ps.length + 3)) := by
  have hr := runs_fold ps.reverse [] ps.length (by simp)
  rw [fold_eq,List.length_reverse,rows,List.map_reverse] at hr
  exact hr

def instanceData (ps : List (Table n)) (p : Table n) : Input.denote :=
  (PermData.ofPerm p,n,rows ps,())

def replyData (ps : List (Table n)) (p : Table n) : Output.denote :=
  some (PermData.ofPerm p⁻¹,n,rows ps,())

theorem inv_data (p : Table n) :
    PermData.inv (PermData.ofPerm p) = PermData.ofPerm p⁻¹ := by
  simp [PermData.inv,PermData.ofPerm]

theorem runs_finish (ps : List (Table n)) (p : Table n) :
    RunsWithin Ctx.empty (base.proc Ty.denote) (finish n (rows ps) (PermData.ofPerm p))
      (replyData ps p) 8 := by
  apply RunsWithin.mono
  case h =>
    unfold finish
    run_step ((Programs.RunsWithin.permInv _).of_eq (inv_data p))
    run_step (Sims.RunsWithin.groupOfProg n (rows ps))
    run_step (RunsWithin.prim _ _)
    exact RunsWithin.prim_le rfl le_rfl
  case hc => exact le_rfl

def bill (n m : ℕ) := m*(allowance n m + 3) + m + 15

theorem runs_entry (ps : List (Table n)) (p : Table n) :
    RunsWithin Ctx.empty (base.proc Ty.denote)
      (entry Ty.denote (instanceData ps p))
      (replyData (compressGenerators ps) p) (bill n ps.length) := by
  apply RunsWithin.mono
  case h =>
    unfold entry
    run_step (RunsWithin.prim _ _)
    run_step (RunsWithin.prim _ _)
    run_step (RunsWithin.prim _ _)
    run_step (RunsWithin.prim _ _)
    run_step (RunsWithin.prim _ _)
    run_step (RunsWithin.prim _ _)
    run_step (RunsWithin.prim _ _)
    run_step (runs_scan ps)
    exact runs_finish _ _
  case hc =>
    simp only [Prim.cost,Prim.eval,Args.head_cons,instanceData,rows_length,bill]
    omega

end GI.RAM.Window.Compact
