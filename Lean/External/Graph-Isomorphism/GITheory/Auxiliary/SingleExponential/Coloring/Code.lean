module

public import GIModel.Codec
public import GITheory.Auxiliary.SingleExponential.Coloring.Marks

@[expose] public section

/-!
# Counting ordinary assignments by self-delimiting words

Each point has a finite binary word. Numbered marks have fixed length inside
the chosen subset of their block. A separating refinement can concatenate a
self-delimiting first word with the unmodified second word. Thus the price
of a recursively lifted test is added once.
-/

namespace GI.Auxiliary.SingleExponential.Coloring

open Equiv GI.Primitive

def bit : Codec Bool where
  put b := [b]
  read
    | [] => none
    | b :: w => some (b,w)
  spec w b r := by cases w <;> simp

@[simp] theorem word_length (w : Bits) : (bit.list.put w).length = 2*w.length+1 := by
  have h : (w.flatMap bit.put).length = w.length := by
    induction w with
    | nil => rfl
    | cons b w ih =>
      rw [List.flatMap_cons,List.length_append,ih,List.length_cons]
      exact Nat.add_comm 1 _
  simp only [Codec.list,List.length_append,Codec.nat_length,h]
  omega

variable {X : Type*} [Fintype X]

abbrev Paint (X : Type*) := X → Bits

def cost (c : Paint X) : ℕ := ∑ x, (c x).length

def blend (c d : Paint X) : Paint X := fun x => bit.list.put (c x) ++ d x

omit [Fintype X] in
theorem blend_eq (c d : Paint X) (x y : X) :
    blend c d x = blend c d y ↔ c x = c y ∧ d x = d y := by
  constructor
  · intro h
    have := congrArg bit.list.read h
    simpa [blend] using this
  · rintro ⟨h,e⟩
    simp [blend,h,e]

theorem blend_cost (c d : Paint X) :
    cost (blend c d) = 2*cost c + Fintype.card X + cost d := by
  simp [cost,blend,Finset.sum_add_distrib,Finset.mul_sum]

theorem cost_comp (c : Paint X) {Y : Type*} [Fintype Y] (e : Y ≃ X) :
    cost (c ∘ e) = cost c := e.sum_comp (fun x => (c x).length)

abbrev Cheap (X : Type*) [Fintype X] (k : ℕ) := {c : Paint X // cost c ≤ k}

noncomputable def order (c : Paint X) : List Bits :=
  List.ofFn (c ∘ (Fintype.equivFin X).symm)

theorem order_injective : Function.Injective (order (X := X)) := by
  intro c d h
  have he := List.ofFn_injective h
  ext x : 1
  simpa using congrFun he (Fintype.equivFin X x)

theorem encoded_length (c : Paint X) :
    ((order c).flatMap bit.list.put).length = 2*cost c + Fintype.card X := by
  rw [← cost_comp c (Fintype.equivFin X).symm]
  simp [order,List.length_flatMap,List.map_ofFn,Fin.sum_ofFn,
    Finset.sum_add_distrib,Finset.mul_sum,cost]

noncomputable def packing (k : ℕ) (c : Cheap X k) :
    Fin (2*k + Fintype.card X) → Bool :=
  let w := (order c.val).flatMap bit.list.put ++ List.replicate (2*(k-cost c.val)) false
  let h : w.length = 2*k + Fintype.card X := by
    dsimp [w]
    rw [List.length_append,encoded_length,List.length_replicate]
    have := c.property
    omega
  fun i => w.get (Fin.cast h.symm i)

theorem packed (k : ℕ) (c : Cheap X k) :
    bit.list.readMany (Fintype.card X) (List.ofFn (packing k c)) =
      some (order c.val,List.replicate (2*(k-cost c.val)) false) := by
  rw [Codec.readMany_iff]
  refine ⟨List.length_ofFn,?_⟩
  apply List.ext_get
  · rw [List.length_ofFn,List.length_append,encoded_length,List.length_replicate]
    have := c.property
    omega
  · intro n h₁ h₂
    rw [List.get_ofFn]
    rfl

noncomputable def pack (k : ℕ) : Cheap X k ↪ (Fin (2*k + Fintype.card X) → Bool) where
  toFun := packing k
  inj' c d h := by
    have he := packed k c
    rw [h,packed] at he
    exact Subtype.ext (order_injective (congrArg Prod.fst (Option.some.inj he.symm)))

instance cheap_finite (k : ℕ) : Finite (Cheap X k) :=
  Finite.of_injective _ (pack k).injective

theorem cheap_card (k : ℕ) : Nat.card (Cheap X k) ≤ 2^(2*k + Fintype.card X) := by
  refine (Nat.card_le_card_of_injective _ (pack k).injective).trans ?_
  simp

end GI.Auxiliary.SingleExponential.Coloring
