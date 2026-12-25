module

public import Isomorphism.First.Alternative.Promotion.Price
public import GIMachine.First.Compress.Plain
public import GIMachine.First.Layout

@[expose] public section

/-!
# Compression with a preserved header

The list compressor is relocated above the driver and the caller's
private registers. It reads the original degree from register 24.
The same block serves the full ambient group and its enlarged base.
-/

noncomputable section
namespace GI.RAM.FrameTable.Promotion

open First.Compress.Plain

def Spare (k : ℕ) (s : State) := ∀ i, 26+k ≤ i → s.reg i = []

theorem Spare.set {k : ℕ} {s : State} (h : Spare k s) {i : ℕ} (hi : i < 26) (w : Bits) :
    Spare k (s.set i w) := by
  intro j hj
  rw [State.set_other _ (by omega : j ≠ i)]
  exact h j hj

def exponent := 4 * First.Compress.Plain.E
def work (n : ℕ) := (n+2)^exponent
def coefficient (k : ℕ) := A (26+k+30) + 17

theorem allowance_le (n : ℕ) : allowance n ≤ work n :=
  Nat.pow_le_pow_right (by omega) (show 20 ≤ exponent by decide)

theorem work_ge (n : ℕ) : n+1 ≤ work n :=
  width_ge.trans (width_le.trans (allowance_le _))

def compress (k : ℕ) := First.relocate 0 (26+k) (First.Compress.Plain.program (26+k+30))
def shrink (k : ℕ) := Program.seq (copy 24 0 4) (compress k)

variable (k : ℕ) {n : ℕ} (ps : List (Window.Table n))

theorem compress_run (s : State) (h : s.reg 0 = Codec.nat.put n ++ list ps)
    (he : Spare k s) (hp : ps.length ≤ n^3+n^2) :
    RunsTo (compress k) s (s.set 0 (list (compressGenerators ps)))
      (A (26+k+30)*work n) := by
  have hm := First.relocate_run 0 (26+k) _ _ _ _
    (First.Compress.Plain.run (26+k+30) ps) s h he (by omega)
  apply hm.mono
  unfold work exponent
  rw [pow_mul]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (compress_width hp) _)

theorem shrink_run (s : State) (h : s.reg 24 = Codec.nat.put n) (h₄ : s.reg 4 = [])
    (he : Spare k s) (hp : ps.length ≤ n^3+n^2) :
    RunsTo (shrink k) (s.set 0 (list ps)) (s.set 0 (list (compressGenerators ps)))
      (coefficient k * work n) := by
  have hc := copy_exec (s.set 0 (list ps)) (show 24 ≠ 0 by decide)
    (show 24 ≠ 4 by decide) (by decide) h₄
  rw [State.set_here,State.set_other _ (show 24 ≠ 0 by decide),h,State.set_set,Codec.nat_length] at hc
  have hm := compress_run k ps _ (State.set_here ..) (he.set (by decide) _) hp
  rw [State.set_set] at hm
  apply (hc.within.seq hm).mono
  rw [coefficient,Nat.add_mul]
  have := work_ge n
  omega

end GI.RAM.FrameTable.Promotion
