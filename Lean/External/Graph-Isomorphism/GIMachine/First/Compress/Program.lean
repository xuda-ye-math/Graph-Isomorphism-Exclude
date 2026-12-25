module

public import GIMachine.First.Compress.Prepare
public import GIMachine.First.Compress.Decode

@[expose] public section

/-!
# A compact intersection request on one register

The input cover and both cosets can have arbitrary generator counts.
The output is the literal faithful payload, with no change to any
other register or to memory. All compiler work is charged explicitly.
-/

noncomputable section

namespace GI.RAM.First.Compress

def program (k : ℕ) := Program.seq prepare (.seq (block k) decode)

def A (k : ℕ) := factor k + 7000

theorem extras (n m l r : ℕ) :
    prepareCost n m l r + 3700*(n+2)^5 + 2 ≤ 7000*(16+n+m+l+r)^5 := by
  have h (v : ℕ) (hn : n+2 ≤ v) (hm : m ≤ v) (hl : l+1 ≤ v) (hr : r+1 ≤ v) :
      prepareCost n m l r + 3700*(n+2)^5 + 2 ≤
      1+(4*v+3)+(1+(880*v^4*v+32)+(1+900*v^4*v+900*v^4*v)) + 3700*v^5 + 2 := by
    unfold prepareCost
    gcongr <;> omega
  apply (h (16+n+m+l+r) (by omega) (by omega) (by omega) (by omega)).trans
  have hv : 0 < 16+n+m+l+r := by omega
  generalize 16+n+m+l+r = v at hv ⊢
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hv.ne'
  rw [Nat.succ_eq_add_one]
  ring_nf
  omega

variable {n : ℕ} (gs : List (Window.Table n)) (a b : GeneratorCoset (Window.Table n))

theorem charge (k : ℕ) :
    1 + prepareCost n gs.length a.generators.length b.generators.length +
      (1 + factor k * volume gs a b ^ E + 3700*(n+2)^5) ≤ A k * volume gs a b ^ E := by
  have low := (extras n gs.length a.generators.length b.generators.length).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (show 5 ≤ E by decide)))
  change _ ≤ 7000 * volume gs a b ^ E at low
  rw [A,Nat.add_mul]
  omega

theorem run (k : ℕ) {n : ℕ} (gs : List (Window.Table n)) (a b : GeneratorCoset (Window.Table n))
    (s : State) (hl : low s) (hh : high k s) :
    RunsTo (program k) (s.set 0 (raw gs a b)) (s.set 0 (target gs a b))
      (A k * volume gs a b ^ E) :=
  ((prepare_run gs a b s hl).seq ((block_run gs a b k s hl hh).seq
    (decode_run gs a b s hl))).mono (charge gs a b k)

def routine : Routine := ⟨program,A,E,run⟩

end GI.RAM.First.Compress
