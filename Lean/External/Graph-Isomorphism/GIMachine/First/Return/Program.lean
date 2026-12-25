module

public import GIMachine.First.Return.Block
public import GIMachine.First.Return.Decode

@[expose] public section

/-!
# Restoring the full paired graph reply

The program uses one fixed lifting solver. Its correctness requires
faithfulness of the first action and membership of the proposed
paired output in the given group. The full paired output is used in
the proof only. The machine receives the first projections alone.
-/

noncomputable section

namespace GI.RAM.First.Return

def restore (L : Lift.Solver) (k : ℕ) := Program.seq prepare (.seq (block L k) decode)

def fee (L : Lift.Solver) (k : ℕ) := factor L k + 5000

theorem fee_positive (L : Lift.Solver) (k : ℕ) : 0 < fee L k := by
  unfold fee
  omega

theorem extras (p x m l : ℕ) :
    1 + prepareCost p x m l + 1 + decodeCost p x l ≤ 5000 * Lift.volume p x m l ^ 5 := by
  unfold prepareCost decodeCost Lift.volume
  ring_nf
  omega

theorem price (L : Lift.Solver) (k p x m l : ℕ) :
    1 + prepareCost p x m l + (1 + factor L k * Lift.volume p x m l ^ exponent L +
      decodeCost p x l) ≤ fee L k * Lift.volume p x m l ^ exponent L := by
  have hv : 0 < Lift.volume p x m l := by unfold Lift.volume; omega
  have ht : 5 ≤ exponent L := by unfold exponent; omega
  have h := (extras p x m l).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hv ht))
  rw [fee,Nat.add_mul]
  omega

theorem restore_pairs {p x : ℕ} (L : Lift.Solver) (k : ℕ)
    (ps ys : List (Window.Table p × Window.Table x))
    (hi : Set.InjOn Prod.fst (listGroup ps : Set (Window.Table p × Window.Table x)))
    (hy : ∀ y ∈ ys, y ∈ listGroup ps)
    (s : State) (hl : low s) (hh : high k s) :
    RunsTo (restore L k) (s.set 0 (Request.header ps ++ firsts ys)) (s.set 0 (result ys))
      (fee L k * Lift.volume p x ps.length ys.length ^ exponent L) :=
  ((prepare_run ps ys s hl).seq
    ((block_run ps ys L k hi hy s hl hh).seq (decode_run ys s hl))).mono (price _ _ _ _ _ _)

theorem restore_run (L : Lift.Solver) (k : ℕ) (w : Graph.Payload) (xs : w.Items)
    (hf : w.FaithfulFirst) (hy : ∀ y ∈ xs, y ∈ listGroup w.body.1)
    (s : State) (hl : low s) (hh : high k s) :
    RunsTo (restore L k)
      (s.set 0 (w.headerColumns ++ (Codec.permutation w.p).list.put (xs.map Prod.fst)))
      (s.set 0 (w.output xs))
      (fee L k * (16+w.p+w.x+w.body.1.length+xs.length)^exponent L) := by
  have hr := restore_pairs L k w.body.1 xs (fun a ha b hb => hf a ha b hb) hy s hl hh
  exact hr

end GI.RAM.First.Return
