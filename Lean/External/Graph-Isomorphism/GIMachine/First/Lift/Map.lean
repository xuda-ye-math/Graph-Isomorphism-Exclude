module

public import GIMachine.First.Lift.Interface
public import GraphIso.Programs.List

@[expose] public section

/-!
# Mapping and tabulation from encoded values

The mathematical list can carry more information than the program input.
Each body receives only the encoding of one item. The proof of the list
rule uses the original item to justify the corresponding output.
-/

namespace GI.RAM.First.Lift

open GraphIso GraphIso.Cost GraphIso.Programs

variable {a b : Ty} {α : Type} {c : ℕ}

private theorem reverse_run (xs : List α) (enc : α → a.denote)
    (f : a.denote → Code Ty.denote b) (F : α → b.denote)
    (hf : ∀ x ∈ xs, RunsWithin Ctx.empty (base.proc Ty.denote) (f (enc x)) (F x) c)
    (acc : List b.denote) :
    RunsWithin Ctx.empty (base.proc Ty.denote)
      (.foldList (a := a) (b := .list b) (xs.map enc) acc
        (fun ys z => .bind (f z) fun y => .op2 .cons y ys))
      ((xs.map F).reverse ++ acc) (xs.length*(c+2)) := by
  induction xs generalizing acc with
  | nil =>
    rw [List.length_nil,Nat.zero_mul,List.map_nil,List.map_nil,List.reverse_nil,List.nil_append]
    exact RunsWithin.foldList_nil
  | cons x xs ih =>
    have first : RunsWithin Ctx.empty (base.proc Ty.denote)
        (.bind (f (enc x)) fun y => .op2 .cons y acc) (F x :: acc) (c+1) :=
      RunsWithin.bind (hf x List.mem_cons_self) (RunsWithin.prim_le rfl le_rfl)
    have next := ih (fun y hy => hf y (List.mem_cons_of_mem _ hy)) (F x :: acc)
    have both := RunsWithin.foldList_cons (a' := a) (b' := .list b)
      (f := fun ys z => .bind (f z) fun y => .op2 .cons y ys) first next
    rw [List.map_cons,List.map_cons,List.reverse_cons,List.append_assoc,List.singleton_append,
      List.length_cons,Nat.succ_mul]
    exact both.mono (by omega)

theorem encoded_map (xs : List α) (enc : α → a.denote)
    (f : a.denote → Code Ty.denote b) (F : α → b.denote)
    (hf : ∀ x ∈ xs, RunsWithin Ctx.empty (base.proc Ty.denote) (f (enc x)) (F x) c) :
    RunsWithin Ctx.empty (base.proc Ty.denote)
      (mapList (a' := a) (xs.map enc) f) (xs.map F) (xs.length*(c+3)+2) := by
  apply RunsWithin.mono
  case h =>
    unfold mapList
    run_step (RunsWithin.prim _ _)
    run_step (reverse_run xs enc f F hf [])
    exact RunsWithin.prim_le (by simp [Prim.eval]) le_rfl
  case hc =>
    simp only [Prim.cost,Args.head_cons,List.append_nil,List.length_reverse,List.length_map,
      Nat.mul_add]
    omega

def series {var : Ty → Type} (n : var .nat) (f : var .nat → Code var b) :
    Code var (.array b) :=
  .bind (.op1 .range n) fun is =>
  .bind (mapList is f) fun ys =>
  .op1 .arrayOfList ys

theorem series_wf {v w : Ty → Type} {Γ : WfCtx v w} {n₁ : v .nat} {n₂ : w .nat}
    {f₁ : v .nat → Code v b} {f₂ : w .nat → Code w b} (hn : ⟨.nat,n₁,n₂⟩ ∈ Γ)
    (hf : WfFun true Γ f₁ f₂) :
    Prog.Wf true Γ (series n₁ f₁) (series n₂ f₂) :=
  .bind (.prim _ (.cons hn .nil)) fun _ _ =>
    .bind (wf_mapList (List.Mem.head _) (hf.mono (fun _ h => List.Mem.tail _ h))) fun _ _ =>
    .prim _ (.cons (List.Mem.head _) .nil)

theorem series_run (n : ℕ) (f : ℕ → Code Ty.denote b) (F : Fin n → b.denote)
    (hf : ∀ i : Fin n, RunsWithin Ctx.empty (base.proc Ty.denote) (f i.val) (F i) c) :
    RunsWithin Ctx.empty (base.proc Ty.denote)
      (series n f) (Array.ofFn F) (n*(c+5)+4) := by
  have e : (List.finRange n).map Fin.val = List.range n := by
    apply List.ext_getElem (by simp)
    intros
    simp
  have h := encoded_map (a := .nat) (List.finRange n) Fin.val f F (fun i _ => hf i)
  rw [e,← List.ofFn_eq_map,List.length_finRange] at h
  apply RunsWithin.mono
  case h =>
    unfold series
    run_step (RunsWithin.prim _ _)
    run_step h
    exact RunsWithin.prim_le List.toArray_ofFn le_rfl
  case hc =>
    simp only [Prim.cost,Args.head_cons,List.length_ofFn,Nat.mul_add]
    omega

end GI.RAM.First.Lift
