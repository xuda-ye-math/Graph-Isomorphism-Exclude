module

public import GIMachine.First.Return.Program
public import GIMachine.First.Layout

@[expose] public section

/-!
# Returning paired solutions through an arbitrary call slot

The original graph wire length bounds both degrees and the input
generator count. For a short output list, squaring that length with
the caller's padding also pays for the entire lifted instance.
-/

noncomputable section

namespace GI.RAM.First.Return

open GI.Graph

def caller (L : Lift.Solver) (slot k : ℕ) := relocate slot k (restore L (k+30))

def A (L : Lift.Solver) (k : ℕ) := fee L (k+30)

def E (L : Lift.Solver) := 2 * exponent L

theorem header_le (w : Payload) :
    w.p+w.x+w.body.1.length+3 ≤ w.encode.length := by
  simp only [Payload.encode,Payload.bodyCodec,Codec.pair,Codec.list,
    List.length_append,Codec.nat_length]
  omega

theorem count_le (p x m l : ℕ) (h : l ≤ p^2) :
    16+p+x+m+l ≤ (p+x+m+3+2)^2 := by
  ring_nf
  omega

theorem caller_size (w : Payload) (xs : w.Items) (hlen : xs.length ≤ w.p^2) :
    16+w.p+w.x+w.body.1.length+xs.length ≤ (w.encode.length+2)^2 :=
  (count_le _ _ _ _ hlen).trans (Nat.pow_le_pow_left (Nat.add_le_add_right (header_le w) _) _)

theorem caller_run (L : Lift.Solver) (slot k : ℕ) (hs : slot < k)
    (w : Payload) (xs : w.Items) (hf : w.FaithfulFirst)
    (hy : ∀ y ∈ xs, y ∈ listGroup w.body.1) (hlen : xs.length ≤ w.p^2)
    (s : State)
    (hw : s.reg slot = w.headerColumns ++ (Codec.permutation w.p).list.put (xs.map Prod.fst))
    (he : ∀ i, k ≤ i → s.reg i = []) :
    RunsTo (caller L slot k) s (s.set slot (w.output xs)) (A L k * (w.encode.length+2)^E L) := by
  have hr := relocate_run slot k _ _ _ _ (restore_run L (k+30) w xs hf hy) s hw he hs
  rw [E,pow_mul]
  exact hr.mono (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (caller_size w xs hlen) _))

end GI.RAM.First.Return
