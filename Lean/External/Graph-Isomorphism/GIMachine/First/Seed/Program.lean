module

public import GIMachine.First.Seed.Prepare

@[expose] public section

/-!
# The initial table accumulator on register zero

The program reads any numbered table. It returns the compressed
first projections and an identity shift, independently of the cell
contents. All other registers and all memory are preserved.
-/

noncomputable section

namespace GI.RAM.First.Seed

open Window

def program (k : ℕ) := Program.seq prepare (.seq (block k) (.seq readReply Request.move))

def A (k : ℕ) := factor k + 3200

variable {p x : ℕ} (ps : List (Window.Table p × Window.Table x))

def start := Compact.localReply (compressGenerators (ps.map Prod.fst)) (1 : Window.Table p)

theorem start_length : (start ps).length ≤ (p+2)^4 := by
  let z : Compact.Reply p := some ⟨compressGenerators (ps.map Prod.fst),1⟩
  have hc : Compact.count z ≤ p*p := Compact.short_count _
  apply (Compact.length z _ hc).trans
  unfold Compact.packetLimit
  ring_nf
  omega

theorem price (n m p c : ℕ) (hp : p ≤ n) (hm : m ≤ (p+2)^4) :
    1 + 1900*(n+2)^5 + (1 + c*(n+2)^exponent + (1 + 1200*(p+1)^5 + (10*m+3))) ≤
      (c+3200)*(n+2)^exponent := by
  have h₁ := Nat.pow_le_pow_right (show 0 < n+2 by omega) (show 5 ≤ exponent by decide)
  have h₂ := (Nat.pow_le_pow_left (show p+1 ≤ n+2 by omega) 5).trans h₁
  have h₃ := (hm.trans (Nat.pow_le_pow_left (show p+2 ≤ n+2 by omega) _)).trans
    (Nat.pow_le_pow_right (show 0 < n+2 by omega) (show 4 ≤ exponent by decide))
  have h₄ := Nat.one_le_pow exponent (n+2) (by omega)
  rw [Nat.add_mul]
  omega

theorem run (k : ℕ) (w : Bits) (s : State) (hl : low s) (hh : high k s) :
    let u := Request.header ps ++ w
    RunsTo (program k) (s.set 0 u) (s.set 0 (start ps)) (A k * (u.length+2)^exponent) := by
  intro u
  have size : p+x+ps.length+w.length ≤ u.length := length ps w
  have hd : Window.ready s := by
    unfold Window.ready clean clearRow clearDigits
    repeat' first | exact hl _ (by decide) | constructor
  have core := block_run ps k u.length (by omega) (by omega) (by omega) s hl hh
  have final := (Compact.decode (ps.map Prod.fst) (1 : Window.Table p)
    (hl 0 (by decide)) (hl 1 (by decide)) hd).seq
    (Request.move_run s (start ps) (hl 0 (by decide)) (hl 1 (by decide)) (hl 29 (by decide)))
  exact ((prepare_run ps w s hl).seq (core.seq final)).mono
    (price u.length _ _ _ (by omega) (start_length ps))

def solver : Sweep.Seed where
  program := program
  A := A
  b := exponent
  run := by
    intro k p x ps cells s hl hh
    rw [packet_split]
    exact run ps k _ s hl hh

end GI.RAM.First.Seed
