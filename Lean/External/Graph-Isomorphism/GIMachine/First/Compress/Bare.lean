module

public import GIMachine.First.Compress.Block

@[expose] public section

/-!
# Compression without an accompanying representative

The basic scan also works on a unary degree and a bare generator list.
It retains the literal first-coordinate generator order.
-/

noncomputable section

namespace GI.RAM.First.Compress.Plain

open Window GraphIso GraphIso.Cost GraphIso.TM GI.Faithful.Window.Closed

abbrev Input := Ty.prod .nat Ty.gens

def entry (var : Ty → Type) (u : var Input) : Code var Ty.gens :=
  .bind (.op1 .fst u) fun n =>
  .bind (.op1 .snd u) fun gs =>
  scan n gs

theorem entry_wf {v w : Ty → Type} (a : v Input) (b : w Input) :
    Prog.Wf true [⟨Input,a,b⟩] (entry v a) (entry w b) :=
  .bind (.prim _ (.cons (List.Mem.head _) .nil)) fun _ _ =>
    .bind (.prim _ (.cons (by simp) .nil)) fun _ _ =>
    scan_wf (by simp) (List.Mem.head _)

variable {n : ℕ} (ps : List (Window.Table n))

def request : Input.denote := (n,Compact.rows ps)

theorem entry_run :
    RunsWithin Ctx.empty (base.proc Ty.denote) (entry Ty.denote (request ps))
      (Compact.rows (compressGenerators ps)) (1+(1+Compact.bill n ps.length)) := by
  unfold entry
  run_step (RunsWithin.prim _ _)
  run_step (RunsWithin.prim _ _)
  exact scan_run ps

theorem in_size : (ser Input (request ps)).length ≤ Compact.width n ps.length := by
  have h := Compact.input_length ps (1 : Window.Table n)
  change (ser Ty.perm _ ++ (ser .nat n ++ (ser Ty.gens (Compact.rows ps) ++ []))).length ≤ _ at h
  rw [List.append_nil,List.length_append] at h
  exact (Nat.le_add_left _ _).trans h

theorem out_size : (ser Ty.gens (Compact.rows (compressGenerators ps))).length ≤
    Compact.width n ps.length := by
  have h := gens_size (Compact.rows_valid (compressGenerators ps))
  rw [Compact.rows_length] at h
  have l := Nat.mul_le_mul_right (permSize n+1) (Compact.short_length ps)
  unfold Compact.width
  omega

theorem trace :
    ∃ tr : Trace Signature.empty,
      Runs Ctx.empty.O (base.proc Ty.denote) (entry Ty.denote (request ps))
        (Compact.rows (compressGenerators ps)) tr ∧
      tr.localCost + (ser Input (request ps)).length +
        (ser Ty.gens (Compact.rows (compressGenerators ps))).length + 1 ≤
        301 * (16+n+ps.length)^8 := by
  obtain ⟨tr,hr,hk,_⟩ := entry_run ps
  rw [Trace.cost_empty] at hk
  have h := (Compact.total_le n ps.length).trans
    (estimate_le _ _ (16+n+ps.length) (by omega) (by omega))
  have hi := in_size ps
  have ho := out_size ps
  have hu := Nat.one_le_pow 8 (16+n+ps.length) (by omega)
  exact ⟨tr,hr,by omega⟩

def block (k : ℕ) := Stacks.Compiler.block base entry (ports k)

def factor (k : ℕ) := Stacks.Compiler.overhead base entry (ports k) * 301^120

def E : ℕ := 8*120

set_option exponentiation.threshold 1024 in
theorem block_run (k : ℕ) (s : State) (hl : low s) (hh : high k s) :
    RunsTo (block k) (s.set 1 (numeral n ++ tagged 10 both ps))
      (s.set 0 (tagged 10 both (compressGenerators ps))) (factor k * (16+n+ps.length)^E) := by
  obtain ⟨tr,hr,hk⟩ := trace ps
  have h := Stacks.Compiler.internal_run base entry entry_wf (x := request ps)
    (v := Compact.rows (compressGenerators ps)) (tr := tr) hr (ports k) (s := s)
    ⟨hl 1 (by decide),hl 0 (by decide),hh⟩
  rw [request,wire_pair,wire_nat,Compact.rows,wire_gens,Compact.rows,wire_gens] at h
  apply h.mono
  have bound := Nat.mul_le_mul_left (Stacks.Compiler.overhead base entry (ports k))
    (Nat.pow_le_pow_left hk 120)
  rwa [Nat.mul_pow,← pow_mul,← Nat.mul_assoc] at bound

end GI.RAM.First.Compress.Plain
