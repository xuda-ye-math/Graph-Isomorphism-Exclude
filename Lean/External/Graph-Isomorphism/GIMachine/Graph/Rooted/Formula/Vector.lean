module

public import GIMachine.Graph.Rooted.Formula.Field

@[expose] public section

/-!
# Unary rows and vectors

The compact row format omits the header. A vector in the public codec
begins with its length. The formulas below support both conventions.
-/

namespace GI.RAM.Formula

variable {α : Type} {Γ : Context α} {n : α → ℕ}

theorem field_range (n : ℕ) (f : ℕ → ℕ) (i : ℕ) (hi : i < n) :
    field ((List.range n).flatMap (fun j => Codec.nat.put (f j))) i = f i := by
  have h := field_fields ((List.range n).map f) i (by simpa using hi)
  simpa [fields, List.flatMap_map, Function.comp_def] using h

theorem field_range_append (n : ℕ) (f : ℕ → ℕ) (tail : Bits) (i : ℕ) (hi : i < n) :
    field ((List.range n).flatMap (fun j => Codec.nat.put (f j)) ++ tail) i = f i := by
  have eq : (List.range n).flatMap (fun j => Codec.nat.put (f j)) = fields ((List.range n).map f) := by
    rw [fields, List.flatMap_map]
  obtain ⟨front, rest, len, e⟩ := fields_at ((List.range n).map f) i (by simpa using hi)
  rw [eq, e, List.append_assoc, List.append_assoc, field_of_eq rfl len]
  simp

theorem field_range_skip (n : ℕ) (f : ℕ → ℕ) (tail : Bits) (i : ℕ) :
    field ((List.range n).flatMap (fun j => Codec.nat.put (f j)) ++ tail) (n+i) =
      field tail i := by
  have h := field_skip ((List.range n).map f) tail i
  simpa only [List.length_map, List.length_range, fields, List.flatMap_map, Function.comp_def]
    using h

theorem Word.fields (hn : Num Γ n) {f : α → ℕ → ℕ}
    (hf : Num Γ.bind (fun z => f z.1 z.2)) :
    Word Γ (fun x => (List.range (n x)).flatMap (fun j => Codec.nat.put (f x j))) :=
  Word.tabulate' hn hf.put

theorem Word.vector (hn : Num Γ n) {f : (x : α) → Fin (n x) → ℕ}
    (hf : Num (Γ.bindFin n) (fun z => f z.1 z.2)) :
    Word Γ (fun x => (Codec.nat.vector (n x)).put (f x)) := by
  apply (hn.put.append
    (Word.tabulateFin hn (f := fun x i => Codec.nat.put (f x i)) hf.put)).congr
  intro x
  change _ = Codec.nat.put (List.ofFn (f x)).length ++ (List.ofFn (f x)).flatMap Codec.nat.put
  rw [List.length_ofFn, List.flatMap_def, List.map_ofFn]
  rfl

end GI.RAM.Formula
