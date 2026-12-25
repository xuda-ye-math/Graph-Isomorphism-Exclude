module

public import GIMachine.Quartic.Field.Basic
public import GIMachine.First.Restrict.Keep
public import GIMachine.First.Restrict.Suffix

@[expose] public section

/-!
# Unary coordinate rows on varying lists

Both dimensions are allowed to vanish. When there are no rows the width
must be supplied independently. Every row carries its own length field,
so one row can also be used as a vector without reformatting.
-/

namespace GI.RAM.Quartic.Coeff

open Formula First.Restrict

section

variable {p : ℕ} {I J : Type} (xs : List I) (cs : List J)

def vector (cs : List J) (f : J → ZMod p) :=
  Codec.nat.list.put (cs.map fun j => (f j).val)

def matrix (xs : List I) (cs : List J) (f : I → J → ZMod p) :=
  Codec.nat.list.list.put (xs.map fun i => cs.map fun j => (f i j).val)

theorem vector_eq (f : J → ZMod p) :
    vector cs f = Codec.nat.put cs.length ++ fields (cs.map fun j => (f j).val) := by
  simp only [vector, Codec.list, List.length_map, fields]

theorem matrix_eq (f : I → J → ZMod p) :
    matrix xs cs f = Codec.nat.put xs.length ++ xs.flatMap fun i => vector cs (f i) := by
  simp only [matrix, Codec.list, List.length_map, List.flatMap_map, vector]

variable [Fact p.Prime]

theorem vector_length (f : J → ZMod p) :
    (vector cs f).length ≤ cs.length + 1 + cs.length * p := by
  unfold vector
  apply le_trans (Codec.list_length_le _ _ p ?_)
  · rw [List.length_map]
  · intro v hv
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hv
    rw [Codec.nat_length]
    exact ZMod.val_lt _

theorem matrix_length (f : I → J → ZMod p) :
    (matrix xs cs f).length ≤ xs.length + 1 + xs.length * (cs.length + 1 + cs.length * p) := by
  unfold matrix
  apply le_trans (Codec.list_length_le _ _ (cs.length + 1 + cs.length * p) ?_)
  · rw [List.length_map]
  · intro v hv
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hv
    exact vector_length cs (f i)

end

variable {α : Type} {Γ : Context α} {p : α → ℕ} {I J : α → Type}
    {xs : ∀ a, List (I a)} {cs : ∀ a, List (J a)}
    {f : ∀ a, I a → J a → ZMod (p a)} {v : ∀ a, J a → ZMod (p a)}

theorem width (hv : Word Γ (fun a => vector (cs a) (v a))) :
    Num Γ (fun a => (cs a).length) :=
  (count_num hv).congr fun _ => List.length_map _

theorem rows (hw : Word Γ (fun a => matrix (xs a) (cs a) (f a))) :
    Num Γ (fun a => (xs a).length) := by
  apply hw.headField.congr
  intro a
  rw [matrix_eq,field_zero]

theorem get (hv : Word Γ (fun a => vector (cs a) (v a)))
    {j : ∀ a, Fin (cs a).length} (hj : Num Γ (fun a => (j a).val)) :
    Coeff Γ (fun a => v a ((cs a).get (j a))) := by
  apply (hv.field (hj.add (Num.const Γ 1))).congr
  intro a
  rw [vector_eq,field_succ,field_fields _ _ (by simp),List.getElem_map]
  rfl

theorem write_vector (hc : Num Γ (fun a => (cs a).length))
    (hv : Coeff (Γ.bindFin fun a => (cs a).length) (fun z => v z.1 ((cs z.1).get z.2))) :
    Word Γ (fun a => vector (cs a) (v a)) :=
  (hc.put.append (map_fields_word (l := cs) (f := fun a j => (v a j).val) hc hv.num)).congr
    fun _ => (vector_eq _ _).symm

theorem write_matrix (hx : Num Γ (fun a => (xs a).length))
    (hw : Word (Γ.bindFin fun a => (xs a).length)
      (fun z => vector (cs z.1) (f z.1 ((xs z.1).get z.2)))) :
    Word Γ (fun a => matrix (xs a) (cs a) (f a)) :=
  (hx.put.append (flatMap_word (l := xs) (f := fun a i => vector (cs a) (f a i)) hx hw)).congr
    fun _ => (matrix_eq _ _ _).symm

end GI.RAM.Quartic.Coeff
