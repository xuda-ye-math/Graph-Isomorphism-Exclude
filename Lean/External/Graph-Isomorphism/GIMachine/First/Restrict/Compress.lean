module

public import GIMachine.First.Layout
public import GIMachine.First.Request.Restore
public import GIMachine.Graph.Rooted.Formula.Field
public import GIMachine.Window.Compact.Packet

@[expose] public section

/-!
# A polynomial formula for compressing an optional coset

The compressor runs above the formula's live registers. It receives the
degree and one complete cell, and returns a complete cell, including
the absent case. The input size covers both degree and generator count.
-/

noncomputable section

namespace GI.RAM.First.Restrict

open Formula Window.Compact
open Window (vacant compact)
open GI.Faithful (Payload)

variable {n : ℕ}

def compactBits (r : Reply n) := (Payload.cosetCodec n).option.put (compact r)

def compressCell (k : ℕ) := Program.seq (external (k+5)) Request.move

def compressFee (k t : ℕ) := (coefficient (k+5)+30) * (estimate t t)^120

theorem power_poly (e : ℕ) : Poly (fun t => (estimate t t)^e) := by
  refine ⟨300^e, (6+2)*e, fun t => ?_⟩
  change (estimate t t)^e ≤ _
  rw [estimate, Nat.mul_assoc 300, ← Nat.pow_add, Nat.mul_pow, Nat.pow_mul]

theorem fee_poly (k : ℕ) : Poly (compressFee k) :=
  (Poly.const (coefficient (k+5)+30)).mul (power_poly 120)

theorem dims (r : Reply n) : n ≤ (packet r).length ∧ count r ≤ (packet r).length := by
  rw [packet, List.length_append, Codec.nat_length]
  refine ⟨by omega, ?_⟩
  cases r with
  | none => exact Nat.zero_le _
  | some a =>
    change a.generators.length ≤ n+1 + (true :: ((Codec.nat.put a.generators.length ++
      a.generators.flatMap (Codec.permutation n).put) ++ (Codec.permutation n).put a.rep)).length
    rw [List.length_cons, List.length_append, List.length_append, Codec.nat_length]
    omega

theorem estimate_le (r : Reply n) {t : ℕ} (ht : (packet r).length ≤ t) :
    estimate n (count r) ≤ estimate t t :=
  Nat.mul_le_mul (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_left (Nat.add_le_add_right ((dims r).1.trans ht) _) _))
    (Nat.pow_le_pow_left (Nat.add_le_add_right ((dims r).2.trans ht) _) _)

theorem io_le (r : Reply n) {t : ℕ} (ht : (packet r).length ≤ t) :
    (packet r).length + (1 + (4*n+3)) + (compactBits r).length ≤ (estimate t t)^120 :=
  (io r).trans ((estimate_le r ht).trans (Nat.le_self_pow (by decide : 120 ≠ 0) _))

theorem compressCell_run (k : ℕ) (r : Reply n) {t : ℕ} (ht : (packet r).length ≤ t)
    (s : State) (hl : low s) (hh : high k s) :
    RunsTo (compressCell k) (s.set 0 (packet r)) (s.set 0 (compactBits r)) (compressFee k t) := by
  have ready : vacant (k+5) s := by
    rintro i (hi | hi)
    · exact hl _ (by omega)
    · exact hh _ (by omega)
  have head := readUnary_exec (s.set 0 (packet r)) (show 0 ≠ 7 by decide) n
    ((Payload.cosetCodec n).option.put r) (State.set_here ..)
  rw [State.set_other _ (show 7 ≠ 0 by decide), hl 7 (by decide), List.append_nil,
    State.set_set] at head
  have run := head.within.seq (run_reply r (count r) (count_le r) ready)
  have mv := Request.move_run s (compactBits r) (hl 0 (by decide)) (hl 1 (by decide))
    (hl 29 (by decide))
  refine (run.seq mv).mono ?_
  have le := Nat.mul_le_mul_left (coefficient (k+5)) (Nat.pow_le_pow_left (estimate_le r ht) 120)
  have small := io_le r ht
  rw [compressFee, Nat.add_mul]
  omega

theorem compact_word {α : Type} {Γ : Context α} {p : α → ℕ} {r : (a : α) → Reply (p a)}
    (hp : Num Γ p) (hr : Word Γ (fun a => (Payload.cosetCodec (p a)).option.put (r a))) :
    Word Γ (fun a => compactBits (r a)) := by
  suffices h : Word Γ (fun a => (compactBits (r a)).reverse) from
    h.reverse.congr (fun _ => List.reverse_reverse _)
  apply (hp.put.append hr).stage
  intro L
  let k := L.base+1
  have power := power_poly 120
  refine ⟨.seq (First.relocate L.base k (compressCell (k+30))) (transfer L.base L.dst),
    _, (fee_poly (k+30)).add (((Poly.const 5).mul power).add (Poly.const 2)), ?_⟩
  intro s a t h le
  have stage := First.relocate_run L.base k _ _ _ _ (compressCell_run (k+30) (r a) le)
    (s.set L.base (packet (r a))) (State.set_here ..) (h.next _).free (Nat.lt_succ_self _)
  rw [State.set_set] at stage
  have run := stage.seq (transfer_exec _ L.output.ne' _ (State.set_here ..)).within
  rw [State.set_set, s.set_eq (h.free _ le_rfl), State.set_other _ L.output.ne] at run
  have := io_le (r a) le
  exact run.mono (by omega)

end GI.RAM.First.Restrict
