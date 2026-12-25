module

public import GIMachine.First.Compress.Interface
public import GIMachine.First.Interface

@[expose] public section

/-!
# Three charged right-to-left scans

The input adapter places the right coset first on the stack. Either
coset carries the cover degree, which the bare cover list also uses.
The output order lets the decoder prepend each decoded record in turn.
-/

noncomputable section

namespace GI.RAM.First.Compress

open Window GraphIso GraphIso.Cost

abbrev Input := Ty.prod Compact.Input (.prod Compact.Input Ty.gens)
abbrev Output := Ty.prod Compact.Output (.prod Compact.Output Ty.gens)

def scan {var : Ty → Type} (n : var .nat) (gs : var Ty.gens) : Code var Ty.gens :=
  .bind (.op1 .reverse gs) fun rs =>
  .bind (.op0 .nil) fun nil =>
  .foldList rs nil (Compact.step n)

def entry (var : Ty → Type) (u : var Input) : Code var Output :=
  .bind (.op1 .fst u) fun b =>
  .bind (.op1 .snd u) fun rest =>
  .bind (.op1 .fst rest) fun a =>
  .bind (.op1 .snd rest) fun gs =>
  .bind (.op1 .snd b) fun group =>
  .bind (.op1 .fst group) fun n =>
  .bind (Compact.entry var b) fun rb =>
  .bind (Compact.entry var a) fun ra =>
  .bind (scan n gs) fun rg =>
  .bind (.op2 .pair ra rg) fun ag =>
  .op2 .pair rb ag

theorem scan_wf {v w : Ty → Type} {Γ : WfCtx v w}
    {n₁ : v .nat} {n₂ : w .nat} {s₁ : v Ty.gens} {s₂ : w Ty.gens}
    (hn : ⟨.nat,n₁,n₂⟩ ∈ Γ) (hs : ⟨Ty.gens,s₁,s₂⟩ ∈ Γ) :
    Prog.Wf true Γ (scan n₁ s₁) (scan n₂ s₂) :=
  .bind (.prim _ (.cons hs .nil)) fun _ _ =>
    .bind (.prim _ .nil) fun _ _ =>
    .foldList (by simp) (List.Mem.head _) fun _ _ _ _ =>
      Compact.step_wf (by simp [hn]) (List.Mem.head _) (by simp)

theorem compact_wf {v w : Ty → Type} {Γ : WfCtx v w}
    {s₁ : v Compact.Input} {s₂ : w Compact.Input} (hs : ⟨Compact.Input,s₁,s₂⟩ ∈ Γ) :
    Prog.Wf true Γ (Compact.entry v s₁) (Compact.entry w s₂) :=
  (Compact.entry_wf s₁ s₂).weaken (fun _ h => by rw [List.mem_singleton] at h; exact h.symm ▸ hs)

theorem entry_wf {v w : Ty → Type} (a : v Input) (b : w Input) :
    Prog.Wf true [⟨Input,a,b⟩] (entry v a) (entry w b) := by
  exact .bind (.prim _ (.cons (List.Mem.head _) .nil)) fun _ _ =>
    .bind (.prim _ (.cons (by simp) .nil)) fun _ _ =>
    .bind (.prim _ (.cons (List.Mem.head _) .nil)) fun _ _ =>
    .bind (.prim _ (.cons (by simp) .nil)) fun _ _ =>
    .bind (.prim _ (.cons (by simp) .nil)) fun _ _ =>
    .bind (.prim _ (.cons (List.Mem.head _) .nil)) fun _ _ =>
    .bind (compact_wf (by simp)) fun _ _ =>
    .bind (compact_wf (by simp)) fun _ _ =>
    .bind (scan_wf (by simp) (by simp)) fun _ _ =>
    .bind (.prim _ (.cons (by simp) (.cons (List.Mem.head _) .nil))) fun _ _ =>
    .prim _ (.cons (by simp) (.cons (List.Mem.head _) .nil))

variable {n : ℕ} (gs : List (Window.Table n)) (a b : GeneratorCoset (Window.Table n))

def request : Input.denote :=
  (Compact.instanceData b.generators b.rep,Compact.instanceData a.generators a.rep,Compact.rows gs)

def response : Output.denote :=
  (Compact.replyData (compressGenerators b.generators) b.rep,
   Compact.replyData (compressGenerators a.generators) a.rep,Compact.rows (compressGenerators gs))

theorem scan_run :
    RunsWithin Ctx.empty (base.proc Ty.denote) (scan n (Compact.rows gs))
      (Compact.rows (compressGenerators gs)) (Compact.bill n gs.length) := by
  apply RunsWithin.mono
  case h =>
    unfold scan
    run_step (RunsWithin.prim _ _)
    run_step (RunsWithin.prim _ _)
    exact Compact.runs_scan gs
  case hc =>
    simp only [Prim.cost,Args.head_cons,Compact.rows_length,Compact.bill]
    omega

theorem entry_run :
    RunsWithin Ctx.empty (base.proc Ty.denote) (entry Ty.denote (request gs a b))
      (response gs a b) (Compact.bill n gs.length + Compact.bill n a.generators.length +
        Compact.bill n b.generators.length + 8) := by
  apply RunsWithin.mono
  case h =>
    unfold entry
    run_step (RunsWithin.prim _ _)
    run_step (RunsWithin.prim _ _)
    run_step (RunsWithin.prim _ _)
    run_step (RunsWithin.prim _ _)
    run_step (RunsWithin.prim _ _)
    run_step (RunsWithin.prim _ _)
    run_step (Compact.runs_entry b.generators b.rep)
    run_step (Compact.runs_entry a.generators a.rep)
    run_step (scan_run gs)
    run_step (RunsWithin.prim _ _)
    exact RunsWithin.prim_le rfl le_rfl
  case hc => simp only [Prim.cost]; omega

end GI.RAM.First.Compress
