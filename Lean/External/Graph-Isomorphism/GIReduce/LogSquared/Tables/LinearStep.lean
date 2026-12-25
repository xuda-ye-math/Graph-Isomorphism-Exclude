module

public import GIReduce.LogSquared.Tables.Pairs

@[expose] public section

/-!
# Uniform descent through a linear parabolic

The chain has at most a steps, each of index at most Q^(2(a+b)).
For a ≤ b the total index is at most the fourth power of the
parabolic index. The same exponent is retained at the recursive call.
-/

set_option autoImplicit false
namespace GI.LogSquared.Star.Linear
open Matrix GI.Tables
open scoped MatrixGroups

variable {F : Type} [Field F] {a b n r B : ℕ}

theorem fix_cost {G X : Type} [Group G] [Finite G] [Finite X] [DecidableEq X]
    (τ : RightAction G X) (l : List X) :
    (fixed τ l).group.index ≤ Nat.card X ^ l.length := by
  induction l with
  | nil =>
    change (⊤ : Subgroup G).index ≤ _
    rw [Subgroup.index_top,List.length_nil,pow_zero]
  | cons x xs ih =>
    have h : (fixed τ (x::xs)).group ≤ (fixed τ xs).group := inf_le_left
    rw [← Subgroup.relIndex_mul_index h,List.length_cons,pow_succ']
    exact Nat.mul_le_mul (fixed_step τ x xs) ih

variable [Finite F]

omit [Field F] [Finite F] in
theorem pair_size :
    Nat.card (Pair F a b) = (Nat.card F ^ (a+b))^2 := by
  rw [Pair,Nat.card_prod,Nat.card_fun,Space,Nat.card_sum,Nat.card_fin,Nat.card_fin,pow_two]

theorem expense (hab : a ≤ b) (hr : 4 ≤ r) :
    (pad (F := F) (b := b) a).range.index ≤ (parabolic F a b).index^r := by
  classical
  rw [← stop_range]
  refine (fix_cost (both F a b) ((List.finRange a).map (probe F b))).trans ?_
  rw [pair_size,List.length_map,List.length_finRange]
  apply le_trans _ (Nat.pow_le_pow_left lower r)
  rw [← pow_mul,← pow_mul,← pow_mul]
  apply Nat.pow_le_pow_right Nat.card_pos
  rw [← Nat.mul_assoc]
  calc
    (a+b)*2*a ≤ (b+b)*2*a := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.add_le_add_right hab _))
    _ = a*b*4 := by ring
    _ ≤ a*b*r := Nat.mul_le_mul_left _ hr

theorem decrease (ha : 0 < a) (hb : 0 < b) :
    1 < (parabolic F a b).index :=
  lt_of_lt_of_le (one_lt_pow₀ Finite.one_lt_card (Nat.mul_pos ha hb).ne') lower

variable [DecidableEq F] (D : Listing (Special F a b)) (A : Listing SL(b,F))
    (τ : RightAction (Special F a b) (Fin n)) (i : Fin n)

def split (hab : a ≤ b) (hr : 4 ≤ r) (hw : (Nat.card F ^ (a+b))^2 ≤ B)
    (hp : τ.stabilizer i ≤ parabolic F a b)
    (C : Refinement (τ.comap (pad a)) i B (((τ.comap (pad a)).stabilizer i).index^r)) :
    Refinement τ i B ((τ.stabilizer i).index^r) :=
  splice (pad a) _ pad_inside (expense hab hr) D A τ i hp
    (fixChain D (both F a b) (pair_size.le.trans hw) ((List.finRange a).map (probe F b)))
    stop_range C

end GI.LogSquared.Star.Linear
