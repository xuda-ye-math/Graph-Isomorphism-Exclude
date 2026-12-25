module

public import GIMachine.Window.Compact.Prepare

@[expose] public section

/-!
# Compressing an optional generator coset on the local bit interface

The standalone subroutine only needs a registered degree and a local
option packet. Its price applies to every generator list and includes
the empty answer branch.
-/

noncomputable section

namespace GI.RAM.Window.Compact

open GI.Faithful

def program (k : ℕ) := Program.branch (.top 0) (.seq prepare (core k)) reject

def coefficient (k : ℕ) := overhead k + 8

theorem extras (n m : ℕ) :
    900*(n+1)^4*(m+1) + 7*n + 9 + 1200*(n+1)^5 ≤ 8 * (estimate n m)^120 := by
  apply le_trans _ (Nat.mul_le_mul_left _ (Nat.le_self_pow (by decide : 120 ≠ 0) _))
  unfold estimate
  ring_nf
  omega

theorem total (n m a : ℕ) :
    1 + (1 + (900*(n+1)^4*(m+1) + 7*n + 6) +
      (1 + a*(estimate n m)^120 + 1200*(n+1)^5)) ≤ (a+8)*(estimate n m)^120 := by
  have h := extras n m
  rw [Nat.add_mul]
  omega

theorem empty_price (n m a : ℕ) : 1+(2*n+5) ≤ (a+8)*(estimate n m)^120 := by
  have h := extras n m
  rw [Nat.add_mul]
  omega

variable {n k : ℕ} {s : State}

theorem run_some (ps : List (Table n)) (p : Table n) (hs : vacant k s) :
    RunsTo (program k) (source s (localReply ps p) n)
      (s.set 1 (localReply (compressGenerators ps) p))
      (coefficient k * (estimate n ps.length)^120) := by
  have hr := (prepare_run ps p hs).seq (core_run ps p k hs)
  have he := RunsTo.choose_yes (b := .top 0) (q := reject)
    (show Test.eval (source s (localReply ps p) n) (.top 0) = true from rfl) hr
  exact he.mono (total n ps.length (overhead k))

theorem run_reply (r : Option (GeneratorCoset (Table n))) (m : ℕ)
    (hm : ∀ z, r = some z → z.generators.length ≤ m) (hs : vacant k s) :
    RunsTo (program k) (source s ((Payload.cosetCodec n).option.put r) n)
      (s.set 1 ((Payload.cosetCodec n).option.put (compact r)))
      (coefficient k * (estimate n m)^120) := by
  cases r with
  | none =>
    have hr := RunsTo.choose_no (b := .top 0) (p := .seq prepare (core k))
      (show Test.eval (source s [false] n) (.top 0) = false from rfl) (reject_run hs n)
    exact hr.mono (empty_price n m (overhead k))
  | some a =>
    exact (run_some a.generators a.rep hs).mono
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (estimate_mono (hm a rfl)) _))

end GI.RAM.Window.Compact
