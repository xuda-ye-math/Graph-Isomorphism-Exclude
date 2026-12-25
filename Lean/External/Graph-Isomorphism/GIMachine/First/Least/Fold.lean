module

public import GIMachine.First.Least.Interface

@[expose] public section

/-!
# Encoded folds over finite data

The encoding need not be injective. A step is justified on the
mathematical data that gave rise to the values seen by the program.
For the reversed traversal the bound is allowed to depend on the
total number of items, including those already processed.
-/

namespace GI.RAM.First.Least

open GraphIso GraphIso.Cost GraphIso.Programs

variable {a b : Ty} {α β : Type} {c m : ℕ} {var : Ty → Type}

theorem forward (xs : List α) (z : β) (e : α → a.denote) (u : β → b.denote)
    (f : b.denote → a.denote → Code Ty.denote b) (F : β → α → β)
    (hf : ∀ y x, x ∈ xs → Check (f (u y) (e x)) (u (F y x)) c) :
    Check (.foldList (a := a) (b := b) (xs.map e) (u z) f)
      (u (xs.foldl F z)) (xs.length*(c+1)) := by
  induction xs generalizing z with
  | nil =>
    rw [List.length_nil,Nat.zero_mul]
    exact RunsWithin.foldList_nil
  | cons x xs ih =>
    have step := hf z x List.mem_cons_self
    have tail := ih (F z x) fun y t ht => hf y t (List.mem_cons_of_mem _ ht)
    rw [List.length_cons,Nat.succ_mul]
    exact (RunsWithin.foldList_cons (a' := a) (b' := b) (f := f) step tail).mono (by omega)

def backward (xs : var (.list a)) (z : var b) (f : var b → var a → Code var b) :
    Code var b :=
  .bind (.op1 .reverse xs) fun l => .foldList l z f

theorem backward_wf {v w : Ty → Type} {Γ : WfCtx v w} {s₁ : v (.list a)} {s₂ : w (.list a)}
    {z₁ : v b} {z₂ : w b}
    {f₁ : v b → v a → Code v b} {f₂ : w b → w a → Code w b}
    (hs : ⟨.list a,s₁,s₂⟩ ∈ Γ) (hz : ⟨b,z₁,z₂⟩ ∈ Γ)
    (hf : ∀ Γ' : WfCtx v w, Γ ⊆ Γ' → ∀ y y' x x',
      ⟨b,y,y'⟩ ∈ Γ' → ⟨a,x,x'⟩ ∈ Γ' → Prog.Wf true Γ' (f₁ y x) (f₂ y' x')) :
    Prog.Wf true Γ (backward s₁ z₁ f₁) (backward s₂ z₂ f₂) :=
  .bind (.prim _ (.cons hs .nil)) fun _ _ =>
    .foldList (List.Mem.head _) (by simp [hz]) fun _ _ _ _ =>
      hf _ (fun _ h => by simp [h]) _ _ _ _ (List.Mem.head _) (by simp)

private theorem backward_aux (xs ys : List α) (e : α → a.denote)
    (f : b.denote → a.denote → Code Ty.denote b) (F : List α → b.denote)
    (hf : ∀ x ∈ xs, ∀ zs : List α, zs.length < m → Check (f (F zs) (e x)) (F (x :: zs)) c)
    (hm : xs.length + ys.length ≤ m) :
    Check (.foldList (a := a) (b := b) (xs.map e) (F ys) f)
      (F (xs.reverse ++ ys)) (xs.length*(c+1)) := by
  induction xs generalizing ys with
  | nil =>
    rw [List.length_nil,Nat.zero_mul,List.reverse_nil,List.nil_append]
    exact RunsWithin.foldList_nil
  | cons x xs ih =>
    rw [List.length_cons] at hm
    have step := hf x List.mem_cons_self ys (by omega)
    have tail := ih (x::ys) (fun t ht => hf t (List.mem_cons_of_mem _ ht))
      (by rw [List.length_cons]; omega)
    rw [List.length_cons,Nat.succ_mul,List.reverse_cons,List.append_assoc,List.singleton_append]
    exact (RunsWithin.foldList_cons (a' := a) (b' := b) (f := f) step tail).mono (by omega)

theorem backward_run (xs : List α) (e : α → a.denote)
    (f : b.denote → a.denote → Code Ty.denote b) (F : List α → b.denote)
    (hf : ∀ x ∈ xs, ∀ zs : List α, zs.length < m → Check (f (F zs) (e x)) (F (x :: zs)) c)
    (hm : xs.length ≤ m) :
    Check (backward (a := a) (xs.map e) (F []) f) (F xs) (xs.length*(c+2)+1) := by
  have hr := backward_aux xs.reverse [] e f F
    (fun x hx => hf x (List.mem_reverse.mp hx)) (by simpa using hm)
  rw [List.reverse_reverse,List.append_nil,List.map_reverse,List.length_reverse] at hr
  refine RunsWithin.bind_le (RunsWithin.prim _ _) hr ?_
  simp only [Prim.cost,Args.head_cons,List.length_map,Nat.mul_add]
  omega

theorem any_run (xs : List α) (e : α → a.denote) (f : a.denote → Code Ty.denote .bool)
    (P : α → Bool) (hf : ∀ x ∈ xs, Check (f (e x)) (P x) c) :
    Check (anyList (a' := a) (xs.map e) f) (xs.any P) (xs.length*(c+2)+1) := by
  have step : ∀ d : Bool, ∀ x ∈ xs, Check
      (.bind (f (e x)) fun y => .op2 .or d y) (d || P x) (c+1) :=
    fun _ x hx => RunsWithin.bind (hf x hx) (RunsWithin.prim_le rfl le_rfl)
  have hr := forward (a := a) (b := .bool) xs false e id
    (fun d x => .bind (f x) fun y => .op2 .or d y) (fun d x => d || P x) step
  have he (l : List α) (z : Bool) : l.foldl (fun d x => d || P x) z = (z || l.any P) := by
    induction l generalizing z with
    | nil => simp
    | cons x xs ih => simp [ih,List.any_cons,Bool.or_assoc]
  rw [he,Bool.false_or] at hr
  refine RunsWithin.bind_le (RunsWithin.prim _ _) hr ?_
  simp only [Prim.cost, Nat.mul_add]
  omega

def select (xs : var (.list a)) (p : var a → Code var .bool) : Code var (.list a) :=
  .bind (.op0 .nil) fun nil =>
  backward xs nil fun acc x =>
    .bind (p x) fun y => .ite y (.op2 .cons x acc) (.ret acc)

theorem select_wf {v w : Ty → Type} {Γ : WfCtx v w} {s₁ : v (.list a)} {s₂ : w (.list a)}
    {p₁ : v a → Code v .bool} {p₂ : w a → Code w .bool}
    (hs : ⟨.list a,s₁,s₂⟩ ∈ Γ) (hp : WfFun true Γ p₁ p₂) :
    Prog.Wf true Γ (select s₁ p₁) (select s₂ p₂) :=
  .bind (.prim _ .nil) fun _ _ =>
    backward_wf (by simp [hs]) (List.Mem.head _) fun _ he _ _ _ _ ha hx =>
      .bind (hp _ (fun _ h => he (List.Mem.tail _ h)) _ _ hx) fun _ _ =>
      .ite (List.Mem.head _) (.prim _ (.cons (by simp [hx]) (.cons (by simp [ha]) .nil)))
        (.ret (by simp [ha]))

theorem select_run (xs : List α) (e : α → a.denote) (f : a.denote → Code Ty.denote .bool)
    (P : α → Bool) (hf : ∀ x ∈ xs, Check (f (e x)) (P x) c) :
    Check (select (a := a) (xs.map e) f) ((xs.filter P).map e) (xs.length*(c+4)+2) := by
  apply RunsWithin.bind_le (c₂ := xs.length*(c+4)+1) (RunsWithin.prim _ _)
  · refine backward_run (a := a) (b := .list a) (c := c+2) xs e
      (fun acc x => .bind (f x) fun y => .ite y (.op2 .cons x acc) (.ret acc))
      (fun zs => (zs.filter P).map e) ?_ le_rfl
    intro x hx zs _
    refine RunsWithin.bind (hf x hx) ?_
    rw [List.filter_cons]
    cases P x
    · exact (RunsWithin.ite_false (RunsWithin.ret _)).mono (by decide)
    · exact RunsWithin.ite_true (RunsWithin.prim_le rfl le_rfl)
  · simp only [Prim.cost]; omega

end GI.RAM.First.Least
