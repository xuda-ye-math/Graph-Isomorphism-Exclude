module

public import GIReduce.Vector.Affine.Assembly.Intersection

@[expose] public section

/-!
# Price of the unrestricted binary test on a small domain

Here the small-domain parameter may be different from the ambient
permutation degree. Only the size bound is used. This allows applying
the estimate to the intersection of two arbitrary permutation cosets.
-/

namespace GI.Vector.Affine.Short

open GI.Faithful GI.Faithful.Window GI.Tables

variable {n D k c : ℕ} (s t : GeneratorCoset (Perm n))
    (hd : 5 ≤ D) (hs : n ≤ ceiling D k)

include hs in
theorem order : (task (query s t)).n ≤ (Scales.mk D).P ^ orderExponent k := by
  rw [task_width,orderExponent,pow_mul,sq]
  exact Nat.mul_le_mul hs hs

include hd hs in
theorem size : (task (query s t)).size ≤ (Scales.mk D).W ^ sizeExponent k := by
  let C := Scales.mk D
  have he := Size.plus C.two_le_P (Nat.pow_le_pow_left C.two_le_P 4) (order s t hs)
  rw [sizeExponent,pow_mul]
  exact he.trans (Nat.pow_le_pow_left (C.P_le_W_pow (by change 2 ≤ D; omega)) _)

include hs in
theorem width : Nat.log 2 (task (query s t)).n + 1 ≤
    (Scales.mk D).r ^ 2 * (orderExponent k + 1) := by
  have he := Nat.log_mono_right (b := 2) (order s t hs)
  rw [Scales.P,← pow_mul,Nat.log_pow (by decide : 1 < 2)] at he
  rw [Nat.mul_add,Nat.mul_one]
  exact Nat.add_le_add he (Nat.one_le_pow _ _ (Scales.mk D).r_pos)

include hd hs in
theorem string (c : ℕ) :
    2^(c*(Nat.log 2 (task (query s t)).n + 1)^8) ≤ (Scales.mk D).W^searchExponent k c := by
  have ht := Nat.pow_le_pow_left (width s t hs) 8
  rw [mul_pow,← pow_mul] at ht
  have hu := ht.trans (Nat.mul_le_mul_right _ ((Scales.mk D).r_pow_le (by change 2 ≤ D; omega) 16))
  rw [searchExponent,Scales.W,← pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  apply (Nat.mul_le_mul_left c hu).trans
  change c * ((2^(16^2)*4*D) * (orderExponent k+1)^8) ≤
    D * (c * (2^(16^2)*4) * (orderExponent k+1)^8)
  rw [Nat.mul_comm _ D,Nat.mul_assoc D,Nat.mul_left_comm c D,Nat.mul_assoc c]

include hd hs in
theorem priced (E : Engine) (hc : E.algorithm.Priced c) :
    (run s t E).2 ≤ (Scales.mk D).W ^ Window.exponent k c 1 := by
  let x := query s t
  have hw : 2 ≤ (Scales.mk D).W := Nat.le_self_pow (show D ≠ 0 by omega) _
  have hu := (setup_bound x).trans (Nat.pow_le_pow_left (size s t hd hs) 9)
  rw [← pow_mul] at hu
  have hv : (task x).bound c ≤ (Scales.mk D).W ^ externalExponent k c :=
    Size.plus hw hu (string s t hd hs c)
  have hm := SmallWork.scan_bound ((task x).small.trans (Nat.le_self_pow (by decide : 12 ≠ 0) _)) 1
  rw [← pow_mul] at hm
  have hb := hm.trans (Nat.pow_le_pow_left (size s t hd hs) _)
  rw [← pow_mul] at hb
  exact (bound s t E hc).trans (Size.plus hw hv hb)

end GI.Vector.Affine.Short
