module

public import GIMachine.First.Align.Raw
public import GIMachine.First.Wreath.View
public import GIMachine.First.Request.Fields

@[expose] public section

/-!
# Parsing the aligned packet in front of an arbitrary suffix

Neither the number of ambient elements nor the matrix cell sizes are
presupposed. In the return direction the final suffix is the whole
numbered answer to the stabilizer instance.
-/

namespace GI.RAM.First.Adjusted

open GI.Tables Formula Restrict

variable {s q : ℕ} (v : Blocks.Raw s q)

def cols := (Packet.columnCodec s q).list.put v.stabilizers

def grid := (Packet.matrixCodec s q).put v.cells

def ambient (w : Bits) := (Codec.permutation s).list.put v.ambient ++ (cols v ++ (grid v ++ w))

section

variable {α : Type} {Γ : Context α} {s q : α → ℕ} {v : (a : α) → Blocks.Raw (s a) (q a)}
    {w : α → Bits} (h : Word Γ (fun a => (v a).encode ++ w a))

include h in
theorem degree_num : Num Γ s := h.headField.congr (fun a => by
  rw [Blocks.Raw.encode, List.append_assoc, field_zero])

include h in
theorem arity_num : Num Γ q := (h.field (Num.const _ 1)).congr (fun a => by
  rw [Blocks.Raw.encode, List.append_assoc, field_succ, List.append_assoc, field_zero])

include h in
theorem body_word :
    Word Γ (fun a => (Codec.permutation (s a)).put (v a).shift ++ ambient (v a) (w a)) := by
  apply (h.afterFields (Num.const _ 2)).congr
  intro a
  simp only [Blocks.Raw.encode, ambient, cols, grid, List.append_assoc, after_succ]
  rfl

include h in
theorem ambient_word : Word Γ (fun a => ambient (v a) (w a)) :=
  ((body_word h).afterFields ((degree_num h).add (Num.const _ 1))).congr
    (fun a => after_perm (v a).shift (ambient (v a) (w a)) 0)

include h in
theorem transporter_word :
    Word Γ (fun a => (Codec.permutation (s a)).put (v a).shift) :=
  (before_word (body_word h) (ambient_word h)).congr (fun _ => before_append _ _)

include h in
theorem pairs_word : Word Γ (fun a => cols (v a) ++ (grid (v a) ++ w a)) :=
  ((ambient_word h).afterFields ((((degree_num h).add (Num.const _ 1)).mul
    (ambient_word h).headField).add (Num.const _ 1))).congr
    (fun a => Blocks.after_list (v a).ambient (cols (v a) ++ (grid (v a) ++ w a)))

include h in
theorem matrixRest_word : Word Γ (fun a => grid (v a) ++ w a) :=
  ((pairs_word h).afterFields (((((degree_num h).add (arity_num h)).add (Num.const _ 2)).mul
    (pairs_word h).headField).add (Num.const _ 1))).congr
    (fun a => skips_pairs _ _ (v a).stabilizers (grid (v a) ++ w a))

include h in
theorem header_word : Word Γ (fun a => Request.header (v a).stabilizers) := by
  have hc : Word Γ (fun a => cols (v a)) :=
    (before_word (pairs_word h) (matrixRest_word h)).congr (fun _ => before_append _ _)
  exact (degree_num h).put.append ((arity_num h).put.append hc)

include h in
theorem suffix_word : Word Γ w :=
  (skipRows_word (degree_num h) (arity_num h) (matrixRest_word h) (arity_num h)).congr
    (fun a => (((skips_cell (s a)).vector (q a)).vector (q a)) (v a).cells (w a))

include h in
theorem grid_word : Word Γ (fun a => grid (v a)) :=
  (before_word (matrixRest_word h) (suffix_word h)).congr (fun _ => before_append _ _)

end

end GI.RAM.First.Adjusted
