module

public import GIReduce.Bound.Ordinary.TopPrincipal.Quartic.Effective.Index

@[expose] public section

/-!
# Digits of a row in the ordered Cartesian list

The first chosen position is most significant. The place value of a
position is the length of the product of all positions after it. No
enumeration of the whole function type is used to read a digit.
-/

namespace GI.Vector.Coordinates.Decompose.Effective

private theorem pair_get {X Y : Type} (l : List X) (s : List Y) (i : Fin l.length)
    (j : Fin s.length) (k : Fin (l ×ˢ s).length)
    (hk : k.val = i.val * s.length + j.val) :
    (l ×ˢ s).get k = (l.get i,s.get j) := by
  induction l with
  | nil => exact Fin.elim0 i
  | cons x l ih =>
    obtain ⟨k,hk'⟩ := k
    change k = _ at hk
    cases i using Fin.cases with
    | zero =>
      have h : k = j.val := by simpa using hk
      change ((x :: l) ×ˢ s)[k] = _
      simp only [List.product_cons]
      rw [List.getElem_append_left (by rw [List.length_map,h]; exact j.isLt),
        List.getElem_map]
      simp [h]
    | succ i =>
      have he : k = s.length + (i.val * s.length + j.val) := by
        simpa only [Fin.val_succ,Nat.succ_mul,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]
          using hk
      have h : i.val * s.length + j.val < (l ×ˢ s).length := by
        rw [List.length_product]
        have ht := Nat.mul_le_mul_right s.length i.isLt
        rw [Nat.succ_mul] at ht
        exact lt_of_lt_of_le (Nat.add_lt_add_left j.isLt _) ht
      let k' : Fin (l ×ˢ s).length := ⟨_,h⟩
      have hr := ih i k' rfl
      change ((x :: l) ×ˢ s)[k] = _
      simp only [List.product_cons]
      rw [List.getElem_append_right (by rw [List.length_map,he];omega)]
      simpa only [List.length_map,he,Nat.add_sub_cancel_left,k',List.get_eq_getElem,
        Fin.val_succ,List.getElem_cons_succ] using hr

variable {X : Type} [DecidableEq X] (n : X → ℕ) [∀ i, NeZero (n i)]

theorem digits_length (t : List X) :
    (indices n t).length = (t.map n).prod := by
  induction t with
  | nil => rfl
  | cons i t ih =>
    rw [indices,List.length_map,List.length_product,List.length_finRange,ih,
      List.map_cons,List.prod_cons]

theorem digits_positive (t : List X) : 0 < (indices n t).length := by
  rw [digits_length]
  exact List.prod_pos fun a h => by
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
    exact NeZero.pos _

theorem digits_divides (t : List X) (j : Fin t.length) :
    n (t.get j) * (indices n (t.drop (j.val+1))).length ∣ (indices n t).length := by
  rw [digits_length,digits_length]
  have ht : t = t.take j.val ++ t.get j :: t.drop (j.val + 1) := by
    have h := List.take_append_drop j.val t
    rw [List.drop_eq_getElem_cons j.isLt] at h
    exact h.symm
  conv_rhs => rw [ht,List.map_append,List.prod_append,List.map_cons,List.prod_cons]
  exact dvd_mul_left _ _

theorem next_digits (a : X) (t : List X) (k : Fin (indices n (a :: t)).length) :
    ∃ (i : Fin (n a)) (j : Fin (indices n t).length),
      i.val = k.val / (indices n t).length ∧
      j.val = k.val % (indices n t).length ∧
      (indices n (a :: t)).get k = Function.update ((indices n t).get j) a i := by
  let L := List.finRange (n a)
  let S := indices n t
  have hp := digits_positive n t
  have hk : k.val < n a * S.length := by
    exact k.isLt.trans_eq (by rw [indices,List.length_map,List.length_product,List.length_finRange])
  let i : Fin (n a) := ⟨k.val / S.length,(Nat.div_lt_iff_lt_mul hp).mpr hk⟩
  let j : Fin S.length := ⟨k.val % S.length,Nat.mod_lt _ hp⟩
  let b : Fin L.length := ⟨i.val,by rw [List.length_finRange]; exact i.isLt⟩
  let r : Fin (L ×ˢ S).length := ⟨k.val,by rw [List.length_product,List.length_finRange];exact hk⟩
  have eq : r.val = b.val * S.length + j.val := (Nat.div_add_mod' _ _).symm
  have hv : L.get b = i := by simp [L,b]
  have he := pair_get L S b j r eq
  rw [hv] at he
  refine ⟨i,j,rfl,rfl,?_⟩
  let f := fun z : Fin (n a) × (∀ i, Fin (n i)) => Function.update z.2 a z.1
  have hg : ((L ×ˢ S).map f).get ⟨r.val,by rw [List.length_map];exact r.isLt⟩ =
      f ((L ×ˢ S).get r) := by simp only [List.get_eq_getElem,List.getElem_map]
  exact hg.trans (congrArg f he)

theorem read_digit (t : List X) (ht : t.Nodup)
    (k : Fin (indices n t).length) (i : Fin t.length) :
    ((indices n t).get k (t.get i)).val =
      k.val / (indices n (t.drop (i.val + 1))).length % n (t.get i) := by
  induction t with
  | nil => exact Fin.elim0 i
  | cons a t ih =>
    obtain ⟨b,c,hb,hc,hk⟩ := next_digits n a t k
    obtain ⟨ha,ht⟩ := List.nodup_cons.mp ht
    rw [hk]
    cases i using Fin.cases with
    | zero =>
      change (Function.update ((indices n t).get c) a b a).val = k.val / (indices n t).length % n a
      rw [Function.update_self,← hb,Nat.mod_eq_of_lt b.isLt]
    | succ i =>
      have ne : t.get i ≠ a := fun h => ha (h ▸ t.get_mem i)
      change (Function.update ((indices n t).get c) a b (t.get i)).val =
        k.val / (indices n (t.drop (i.val + 1))).length % n (t.get i)
      rw [Function.update_of_ne ne,ih ht c i,hc,← Nat.mod_mul_left_div_self,
        Nat.mod_mod_of_dvd _ (digits_divides n t i),Nat.mod_mul_left_div_self]

end GI.Vector.Coordinates.Decompose.Effective
