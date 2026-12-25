module

public import Isomorphism.Quartic.Model.Entry

@[expose] public section

/-!
# Recovering the meaning of the partition key

The number of slots distinguishes the two ways to enter. Every top
permutation at a cut is then forced by its action on owners. The whole
frame has a unique slot and no top points. All lifts in either case
are the pointwise restrictions specified by the key.
-/

namespace GI.Quartic.Large.Entry

open GI.Faithful GI.RAM.FrameTable
open GI.Graph.FirstPlans.Alternative.Promoted (prefixSelector)

variable {d : ℕ} {j : Internal d} {F : Ordinary.Frame j}

theorem cut_many {x : Faithful.Input d} (t : Terminal x cutMonomial)
    (hs : 1 < x.degree) : 1 < t.m := by
  by_contra! hn
  let a := t.cell ⟨0,by omega⟩
  have all (i : Fin x.degree) : t.cell i = a := Fin.ext (by omega)
  let e : {i // t.cell i = a} ≃ Fin x.degree :=
    ⟨Subtype.val, fun i => ⟨i,all i⟩, fun _ => rfl, fun _ => rfl⟩
  have h := t.small a
  rw [Nat.card_congr e,Nat.card_fin,Nat.pow_two] at h
  exact (Nat.not_lt_of_ge h) (by
    simpa using Nat.mul_lt_mul_of_pos_left hs (show 0 < x.degree by omega))

theorem slots_pos (h : Entry F) : 0 < F.m := by
  cases h with
  | whole j => exact Nat.zero_lt_one
  | cut hd x hs => exact Nat.zero_lt_one.trans (cut_many (prefixSelector.choose hd x hs) hs)

theorem degree (h : Entry F) : F.degree = if F.m = 1 then 0 else F.m := by
  cases h with
  | whole j => rfl
  | cut hd x hs =>
    let t := prefixSelector.choose hd x hs
    change t.m = if t.m = 1 then 0 else t.m
    exact (ite_eq_right (ne_of_gt (cut_many t hs))).symm

theorem owner (h : Entry F) : F.m = 1 ∨ Function.Surjective F.owner := by
  cases h with
  | whole j => exact Or.inl rfl
  | cut hd x hs => exact Or.inr (prefixSelector.choose hd x hs).onto

theorem top (h : Entry F) : F.degree = 0 ∨ HEq F.top F.slots := by
  cases h with
  | whole j => exact Or.inl rfl
  | cut hd x hs => exact Or.inr HEq.rfl

theorem pointwise (h : Entry F) : Pointwise F := by
  cases h with
  | whole j => exact whole_pointwise j
  | cut hd x hs => exact terminal_pointwise (prefixSelector.choose hd x hs)

theorem key_injective {n m : ℕ} : Function.Injective (@Promotion.key n m) := by
  intro x y h
  have he : owners x = owners y := List.append_cancel_left h
  have hv : (Codec.nat.vector n).put (fun z => (x z).val) =
      (Codec.nat.vector n).put (fun z => (y z).val) := by
    simpa only [owners,RAM.fields_cons,RAM.fields,List.flatMap_cons,Codec.vector,Codec.via,
      Codec.list,List.length_ofFn] using he
  funext i
  exact Fin.ext (congrFun ((Codec.nat.vector n).injective hv) i)

end GI.Quartic.Large.Entry
