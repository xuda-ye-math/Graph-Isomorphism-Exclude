module

public import GIMachine.First.Adjusted.Reduction
public import GIMachine.First.Align.Coset
public import GIMachine.First.Align.Service
public import GIMachine.First.Seed.Program
public import GIMachine.First.Return.Program
public import GIMachine.First.Lift.Solver

@[expose] public section

/-!
# Reconstructing the reduced pair list

The seed procedure compresses the first column. Its identity shift
and option tag are stripped before the lifting procedure restores
the corresponding second column using the uncompressed header.
-/

noncomputable section

namespace GI.RAM.First.Adjusted

open GI.Tables GI.Faithful Formula

variable {α : Type} {Γ : Context α} {s q : α → ℕ}
    {ps ys : (a : α) → Tables.Columns (s a) (q a)}

theorem seed_word (h : Word Γ (fun a => Request.header (ps a))) :
    Word Γ (fun a => Seed.start (ps a)) := by
  refine Align.service Seed.program (fun k t => Seed.A k * (t+2)^Seed.exponent)
    (fun k => (Poly.const _).mul (Align.poly_pow (Poly.input.add (Poly.const 2)) _)) ?_ h
  intro k a t le u hl hh
  have step := Seed.run (ps a) k [] u hl hh
  simp only [List.append_nil] at step
  exact step.mono (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right le 2) Seed.exponent))

theorem firsts_word (hr : ∀ a, Reduction (ps a) (ys a))
    (h : Word Γ (fun a => Request.header (ps a))) :
    Word Γ (fun a => Return.firsts (ys a)) := by
  have hs : Num Γ s := h.headField.congr (fun _ => field_zero _ _)
  have ht : Word Γ (fun a => Align.coset (compressGenerators ((ps a).map Prod.fst)) 1) :=
    ((seed_word h).drop (Num.const _ 1)).congr (fun _ => rfl)
  apply (Restrict.before_word ht (Align.shift_word hs ht)).congr
  intro a
  rw [Align.shift_eq, Return.firsts, (hr a).compressed]
  exact Restrict.before_append _ _

theorem restore_word (L : Lift.Solver) (hr : ∀ a, Reduction (ps a) (ys a))
    (h : Word Γ (fun a => Request.header (ps a) ++ Return.firsts (ys a))) :
    Word Γ (fun a => Return.result (ys a)) := by
  refine Align.service (Return.restore L) (fun k t => Return.fee L k * (16+t)^Return.exponent L)
    (fun _ => (Poly.const _).mul (Align.poly_pow ((Poly.const 16).add Poly.input) _)) ?_ h
  intro k a t le u hl hh
  apply (Return.restore_pairs L k (ps a) (ys a) (hr a).faithful (hr a).inside u hl hh).mono
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_left
  simp only [Request.header, Return.firsts, Codec.list, List.length_map, List.length_append,
    Codec.nat_length] at le
  unfold Lift.volume
  omega

theorem reduced_word (hr : ∀ a, Reduction (ps a) (ys a))
    (h : Word Γ (fun a => Request.header (ps a))) :
    Word Γ (fun a => (Packet.columnCodec (s a) (q a)).list.put (ys a)) :=
  restore_word Lift.solver hr (h.append (firsts_word hr h))

end GI.RAM.First.Adjusted
