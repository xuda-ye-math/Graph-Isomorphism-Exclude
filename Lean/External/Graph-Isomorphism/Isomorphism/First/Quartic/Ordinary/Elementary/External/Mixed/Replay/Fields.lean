module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Replay.Frames

@[expose] public section

/-!
# Reading and extending variable length reply tapes
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.Replay

open Formula Image

universe u

def wrap (v : Bits) : Bits := Codec.nat.put v.length ++ v

def body (v : Bits) : Bits := v.drop (field v 0 + 1)

def rest (v : Bits) : Bits := (body v).drop (field v 0)

def part (v : Bits) : Bits := ((body v).reverse.drop (rest v).length).reverse

@[simp] theorem body_tag (n : ℕ) (v : Bits) : body (Codec.nat.put n ++ v) = v := by
  unfold body
  rw [field_zero,← Codec.nat_length,List.drop_left]

@[simp] theorem rest_wrap (v w : Bits) : rest (wrap v ++ w) = w := by
  rw [rest,wrap,List.append_assoc,body_tag,field_zero,List.drop_left]

@[simp] theorem part_wrap (v w : Bits) : part (wrap v ++ w) = v := by
  rw [part,rest_wrap,wrap,List.append_assoc,body_tag,List.reverse_append]
  rw [← List.length_reverse (as := w),List.drop_left,List.reverse_reverse]

def receipts (l : List Bits) : Bits := Codec.nat.put l.length ++ l.flatMap wrap

def more (b w : Bits) : Bits := Codec.nat.put (field b 0+1) ++ (body b ++ wrap w)

@[simp] theorem more_receipts (l : List Bits) (w : Bits) :
    more (receipts l) w = receipts (l ++ [w]) := by
  simp [more,receipts]

variable {α : Type} {Γ : Context α} {v w : α → Bits}

theorem wrapping (h : Word Γ v) : Word Γ (fun a => wrap (v a)) :=
  h.length.put.append h

theorem payload (h : Word Γ v) : Word Γ (fun a => body (v a)) :=
  h.drop (h.headField.add (Num.const _ 1))

theorem suffix (h : Word Γ v) : Word Γ (fun a => rest (v a)) :=
  (payload h).drop h.headField

theorem leading (h : Word Γ v) : Word Γ (fun a => part (v a)) :=
  ((payload h).reverse.drop (suffix h).length).reverse

theorem extend (h : Word Γ v) (g : Word Γ w) :
    Word Γ (fun a => more (v a) (w a)) :=
  (h.headField.add (Num.const _ 1)).put.append ((payload h).append (wrapping g))
end GI.RAM.First.Quartic.Inflation.Affine.Mixed.Replay

