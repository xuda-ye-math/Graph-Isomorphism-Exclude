module

public import GIMachine.First.Adjusted.Scope
public import GIMachine.First.Align.Coset
public import GIMachine.First.Wreath.Values

@[expose] public section

/-!
# Multiplication by an alignment on the right

The option tag and the entire counted generator list are preserved.
Only the representative changes. Its arguments are permuted directly
on return and by inverse images on descent.
-/

namespace GI.RAM.First.Adjusted

open GI.Tables GI.Faithful Formula

def image (u : Bits) (i : ℕ) := field u (i+1) - 1

def move (rev : Bool) (s : ℕ) (u : Bits) :=
  if rev then Blocks.inverse s (image u) else image u

def rewriteRep (rev : Bool) (s : ℕ) (u w : Bits) :=
  Meet.writeRow s (fun i => Align.atShift s w (move rev s u i) + 1)

def shift (rev : Bool) (s : ℕ) (u w : Bits) :=
  if w.headD false then
    true :: (Restrict.before w.tail (Align.shift s w.tail) ++ rewriteRep rev s u w.tail)
  else [false]

section

variable {s : ℕ} (u : Perm s) (rev : Bool)

theorem image_eq (i : Fin s) : image ((Codec.permutation s).put u) i.val = (u i).val := by
  have e := Meet.value_at u i []
  rw [List.append_nil] at e
  rw [image, e, Nat.add_sub_cancel]

theorem move_eq (i : Fin s) :
    move rev s ((Codec.permutation s).put u) i.val = ((if rev then u⁻¹ else u) i).val := by
  cases rev
  · exact image_eq u i
  · exact Blocks.inverse_eq u _ (image_eq u) i

theorem rewriteRep_eq (z : GeneratorCoset (Perm s)) :
    rewriteRep rev s ((Codec.permutation s).put u) (Align.coset z.generators z.rep) =
      (Codec.permutation s).put (z.rep * (if rev then u⁻¹ else u)) := by
  apply Meet.writeRow_eq
  intro i
  rw [move_eq, Align.atShift_eq, Equiv.Perm.mul_apply]

theorem shift_eq (z : Answer (Perm s)) :
    shift rev s ((Codec.permutation s).put u) (Meet.tag z) =
      Meet.tag (Fixed.shift (if rev then u⁻¹ else u) z) := by
  cases z with
  | none => rfl
  | some z =>
    change true :: (Restrict.before (Align.coset z.generators z.rep)
      (Align.shift s (Align.coset z.generators z.rep)) ++
      rewriteRep rev s _ (Align.coset z.generators z.rep)) = _
    rw [Align.shift_eq, rewriteRep_eq, Align.coset]
    exact congrArg (fun t => true :: (t ++ _)) (Restrict.before_append _ _)

end

variable {α : Type} {Γ : Context α} {s i : α → ℕ} {u w : α → Bits}

theorem image_num (hu : Word Γ u) (hi : Num Γ i) :
    Num Γ (fun a => image (u a) (i a)) :=
  (hu.field (hi.add (Num.const _ 1))).sub (Num.const _ 1)

theorem move_num (rev : Bool) (hs : Num Γ s) (hu : Word Γ u) (hi : Num Γ i) :
    Num Γ (fun a => move rev (s a) (u a) (i a)) := by
  cases rev
  · exact image_num hu hi
  · exact Blocks.inverse_num (f := fun a => image (u a)) hs
      (image_num hu.lift (Num.index Γ)) hi

theorem shift_word (rev : Bool) (hs : Num Γ s) (hu : Word Γ u) (hw : Word Γ w) :
    Word Γ (fun a => shift rev (s a) (u a) (w a)) := by
  have ht := Blocks.tail_word hw
  have hr := Restrict.before_word ht (Align.shift_word hs ht)
  have hi := move_num rev hs.lift hu.lift (Num.index Γ)
  have row := Meet.writeRow_word hs (f := fun a j =>
      Align.atShift (s a) (w a).tail (move rev (s a) (u a) j) + 1)
    ((Align.atShift_num hs.lift ht.lift hi).add (Num.const _ 1))
  exact hw.iteTop ((Word.bit _ true).append (hr.append row)) (Word.bit _ false)

end GI.RAM.First.Adjusted

