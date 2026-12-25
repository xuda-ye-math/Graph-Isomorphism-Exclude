module

public import GIMachine.First.Meet.Expressions
public import GIMachine.First.Restrict.Columns

@[expose] public section

/-!
# Reading a reply without shortening the generator list

A present answer contains a counted list followed by a single
permutation. The byte string here is the payload after its option
tag. The representative is read via the suffix remaining after the
counted list.
-/

namespace GI.RAM.First.Align

open Formula Tables
open GI.Faithful (Perm Payload)

def countAt (w : Bits) := field w 0

def atGen (n : ℕ) (w : Bits) (i j : ℕ) := Meet.image (n+1) w i j - 1

def shift (n : ℕ) (w : Bits) := afterFields w ((n+1)*countAt w+1)

def atShift (n : ℕ) (w : Bits) (j : ℕ) := field (shift n w) (j+1) - 1

variable {n : ℕ} (gs : List (Perm n)) (u : Perm n)

def coset := (Payload.cosetCodec n).put ⟨gs,u⟩

theorem countAt_eq : countAt (coset gs u) = gs.length := by
  change field ((Codec.nat.put gs.length ++ gs.flatMap (Codec.permutation n).put) ++
    (Codec.permutation n).put u) 0 = _
  rw [List.append_assoc,field_zero]

theorem atGen_eq (i : Fin gs.length) (j : Fin n) :
    atGen n (coset gs u) i.val j.val = (gs.get i j).val := by
  have e := Meet.image_eq (n+1) (Codec.permutation n).put id (fun v tail a =>
    Meet.value_at v a tail) Meet.skip_perm
    gs gs.length ((Codec.permutation n).put u) i j
  change Meet.image _ ((Codec.nat.put gs.length ++ gs.flatMap (Codec.permutation n).put) ++
    (Codec.permutation n).put u) _ _ - 1 = _
  rw [List.append_assoc,e,Nat.add_sub_cancel]
  rfl

theorem shift_eq : shift n (coset gs u) = (Codec.permutation n).put u := by
  rw [shift,countAt_eq]
  change afterFields ((Codec.nat.put gs.length ++ gs.flatMap (Codec.permutation n).put) ++
    (Codec.permutation n).put u) _ = _
  rw [List.append_assoc,Restrict.after_succ]
  simpa only [Nat.add_zero,afterFields] using Restrict.after_perms gs ((Codec.permutation n).put u) 0

theorem atShift_eq (j : Fin n) : atShift n (coset gs u) j.val = (u j).val := by
  rw [atShift,shift_eq]
  have h := Meet.value_at u j []
  rw [List.append_nil] at h
  rw [h,Nat.add_sub_cancel]

variable {α : Type} {Γ : Context α} {k i j : α → ℕ} {w : α → Bits}

theorem countAt_num (h : Word Γ w) : Num Γ (fun a => countAt (w a)) := h.headField

theorem atGen_num (hn : Num Γ k) (h : Word Γ w) (hi : Num Γ i) (hj : Num Γ j) :
    Num Γ (fun a => atGen (k a) (w a) (i a) (j a)) :=
  (Meet.image_num (hn.add (Num.const _ 1)) h hi hj).sub (Num.const _ 1)

theorem shift_word (hn : Num Γ k) (h : Word Γ w) :
    Word Γ (fun a => shift (k a) (w a)) :=
  h.afterFields (((hn.add (Num.const _ 1)).mul h.headField).add (Num.const _ 1))

theorem atShift_num (hn : Num Γ k) (h : Word Γ w) (hj : Num Γ j) :
    Num Γ (fun a => atShift (k a) (w a) (j a)) :=
  ((shift_word hn h).field (hj.add (Num.const _ 1))).sub (Num.const _ 1)

end GI.RAM.First.Align
