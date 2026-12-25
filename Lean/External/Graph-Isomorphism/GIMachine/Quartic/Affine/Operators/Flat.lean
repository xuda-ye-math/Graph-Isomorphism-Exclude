module

public import GIMachine.Quartic.Field.Wire

@[expose] public section

/-!
# Flattening and recovering an ordered table of scalar entries

The outer and inner list orders agree with the product order used by
the operator probes. Rows have independent unary headers, so removing
or restoring them also works when the inner list is empty.
-/

namespace GI.RAM.Quartic.Operators

open Formula First.Restrict

section

variable {p : ℕ} {I J : Type} (xs : List I) (cs : List J) (f : I → J → ZMod p)

def block (cs : List J) (v : J → ZMod p) := fields (cs.map fun c => (v c).val)

theorem flattened : Coeff.vector (xs ×ˢ cs) (fun z => f z.1 z.2) =
    Codec.nat.put (xs.length * cs.length) ++ xs.flatMap fun i => block cs (f i) := by
  rw [Coeff.vector_eq,List.length_product]
  apply congrArg (fun t => Codec.nat.put (xs.length * cs.length) ++ t)
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.product_cons,List.map_append,fields,List.flatMap_append,List.flatMap_cons,
      List.map_map] at ih ⊢
    rw [ih]
    rfl

theorem skip_block (v : J → ZMod p) (w : Bits) (k : ℕ) :
    afterFields (block cs v ++ w) (cs.length + k) = afterFields w k := by
  simpa only [block,List.length_map] using after_unary (cs.map fun j => (v j).val) w k

theorem suffix_block (i : Fin xs.length) :
    ∃ tail, afterFields (xs.flatMap fun x => block cs (f x)) (i.val * cs.length) =
      block cs (f (xs.get i)) ++ tail := by
  induction xs with
  | nil => exact Fin.elim0 i
  | cons x xs ih =>
    cases i using Fin.cases with
    | zero =>
      refine ⟨xs.flatMap fun y => block cs (f y),?_⟩
      rw [Fin.val_zero,Nat.zero_mul,List.flatMap_cons]
      rfl
    | succ j =>
      rw [Fin.val_succ,Nat.succ_mul,Nat.add_comm,List.flatMap_cons,skip_block]
      exact ih j

end

variable {α : Type} {Γ : Context α} {p : α → ℕ} {I J : α → Type}
    (xs : ∀ a, List (I a)) (cs : ∀ a, List (J a)) (f : ∀ a, I a → J a → ZMod (p a))

theorem flatten (hc : Num Γ (fun a => (cs a).length))
    (hm : Word Γ (fun a => Coeff.matrix (xs a) (cs a) (f a))) :
    Word Γ (fun a => Coeff.vector (xs a ×ˢ cs a) (fun z => f a z.1 z.2)) := by
  let n := fun a => (xs a).length
  have hx := Coeff.rows hm
  have hrow := Coeff.row (hc.liftFin n) (hm.liftFin n) (i := Sigma.snd) (Num.finIndex Γ n)
  have hb := flatMap_word (l := xs) (f := fun a x => block (cs a) (f a x)) hx
    ((hrow.afterFields (Num.const _ 1)).congr fun _ => by rw [Coeff.vector_eq,after_one]; rfl)
  exact ((hx.mul hc).put.append hb).congr fun _ => (flattened ..).symm

theorem unflatten (hx : Num Γ (fun a => (xs a).length))
    (hc : Num Γ (fun a => (cs a).length))
    (hm : Word Γ (fun a => Coeff.vector (xs a ×ˢ cs a) (fun z => f a z.1 z.2))) :
    Word Γ (fun a => Coeff.matrix (xs a) (cs a) (f a)) := by
  let n := fun a => (xs a).length
  apply Coeff.write_matrix hx
  have stride := hc.liftFin n
  have rest := (hm.liftFin n).afterFields (((Num.finIndex Γ n).mul stride).add (Num.const _ 1))
  apply (stride.put.append (before_word rest (rest.afterFields stride))).congr
  intro z
  obtain ⟨tail,eq⟩ := suffix_block (xs z.1) (cs z.1) (f z.1) z.2
  have skip : afterFields (block (cs z.1) (f z.1 ((xs z.1).get z.2)) ++ tail)
      (cs z.1).length = tail := skip_block _ _ _ 0
  rw [flattened,after_succ,eq,skip,before_append,Coeff.vector_eq]
  rfl

end GI.RAM.Quartic.Operators
