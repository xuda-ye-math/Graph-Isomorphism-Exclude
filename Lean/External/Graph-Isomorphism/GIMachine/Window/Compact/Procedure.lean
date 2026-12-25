module

public import GraphIso.Sims.Wf
public import GraphIso.Reductions.Data

@[expose] public section

/-!
# A closed Schreier–Sims compression program

One reverse traversal suffices. The accumulator consists of the rows
kept so far. A row is prepended exactly when the implemented membership
test rejects it. The representative is inverted for the reply decoder.
-/

namespace GI.RAM.Window.Compact

open GraphIso GraphIso.Cost GraphIso.Programs GraphIso.Sims

abbrev Input := Ty.coset .unit
abbrev Output := Ty.answer .unit

abbrev Code (var : Ty → Type) := Prog Signature.empty (.unit,.unit) var

def base : WfProc Signature.empty .unit .unit where
  proc _ x := .ret x
  wf _ _ _ _ := .ret (List.Mem.head _)

def step {var : Ty → Type} (n : var .nat) (acc : var Ty.gens) (p : var Ty.perm) :
    Code var Ty.gens :=
  .bind (memProg n acc p) fun b => .ite b (.ret acc) (.op2 .cons p acc)

def finish {var : Ty → Type} (n : var .nat) (ps : var Ty.gens) (p : var Ty.perm) :
    Code var Output :=
  .bind (permInv p) fun q =>
  .bind (groupOfProg n ps) fun g =>
  .bind (.op2 .pair q g) fun c => .op1 .some c

def entry (var : Ty → Type) (x : var Input) : Code var Output :=
  .bind (.op1 .fst x) fun p =>
  .bind (.op1 .snd x) fun g =>
  .bind (.op1 .fst g) fun n =>
  .bind (.op1 .snd g) fun data =>
  .bind (.op1 .fst data) fun gs =>
  .bind (.op1 .reverse gs) fun xs =>
  .bind (.op0 .nil) fun nil =>
  .bind (.foldList xs nil (step n)) fun ps => finish n ps p

variable {v w : Ty → Type} {Γ : WfCtx v w}
  {n₁ : v .nat} {n₂ : w .nat} {s₁ : v Ty.gens} {s₂ : w Ty.gens}
  {p₁ : v Ty.perm} {p₂ : w Ty.perm}

theorem step_wf (hn : ⟨.nat,n₁,n₂⟩ ∈ Γ) (hs : ⟨Ty.gens,s₁,s₂⟩ ∈ Γ)
    (hp : ⟨Ty.perm,p₁,p₂⟩ ∈ Γ) :
    Prog.Wf true Γ (step n₁ s₁ p₁) (step n₂ s₂ p₂) := by
  exact .bind (wf_memProg hn hs hp) fun _ _ =>
    .ite (List.Mem.head _) (.ret (by simp [hs]))
      (.prim _ (.cons (by simp [hp]) (.cons (by simp [hs]) .nil)))

theorem finish_wf (hn : ⟨.nat,n₁,n₂⟩ ∈ Γ) (hs : ⟨Ty.gens,s₁,s₂⟩ ∈ Γ)
    (hp : ⟨Ty.perm,p₁,p₂⟩ ∈ Γ) :
    Prog.Wf true Γ (finish n₁ s₁ p₁) (finish n₂ s₂ p₂) := by
  exact .bind (wf_permInv hp) fun _ _ =>
    .bind (wf_groupOfProg (by simp [hn]) (by simp [hs])) fun _ _ =>
    .bind (.prim _ (.cons (by simp) (.cons (List.Mem.head _) .nil))) fun _ _ =>
    .prim _ (.cons (List.Mem.head _) .nil)

theorem entry_wf (x : v Input) (y : w Input) :
    Prog.Wf true [⟨Input,x,y⟩] (entry v x) (entry w y) := by
  exact .bind (.prim _ (.cons (List.Mem.head _) .nil)) fun _ _ =>
    .bind (.prim _ (.cons (by simp) .nil)) fun _ _ =>
    .bind (.prim _ (.cons (List.Mem.head _) .nil)) fun _ _ =>
    .bind (.prim _ (.cons (by simp) .nil)) fun _ _ =>
    .bind (.prim _ (.cons (List.Mem.head _) .nil)) fun _ _ =>
    .bind (.prim _ (.cons (List.Mem.head _) .nil)) fun _ _ =>
    .bind (.prim _ .nil) fun _ _ =>
    .bind (.foldList (by simp) (List.Mem.head _) fun _ _ _ _ =>
      step_wf (by simp) (List.Mem.head _) (by simp)) fun _ _ =>
    finish_wf (by simp) (List.Mem.head _) (by simp)

end GI.RAM.Window.Compact
