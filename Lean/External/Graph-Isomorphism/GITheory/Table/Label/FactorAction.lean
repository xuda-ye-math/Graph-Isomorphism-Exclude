module

public import GITheory.Table.Label.Columns
public import GITheory.Group.Simple.Conjugation

@[expose] public section

/-!
# Computing the permutation of displayed simple factors

Apply the automorphism to one nonidentity element of a coordinate
subgroup. There is precisely one nontrivial coordinate in its image.
This computes the factor permutation and an evaluation homomorphism
for each moving coordinate.
-/

namespace GI.Tables.Label.Factors

open GI.Simple

variable {T H : Type} [Group T] [IsSimpleGroup T] [Group.IsPerfect T] [Group H] {a : ℕ}
    (δ : H →* MulAut (Fin a → T)) (t : T) (ht : t ≠ 1)

def single (i : Fin a) : T →* (Fin a → T) := MonoidHom.mulSingle (fun _ => T) i

omit [IsSimpleGroup T] [Group.IsPerfect T] in
theorem single_apply (i : Fin a) (x : T) : single i x i = x :=
  Pi.mulSingle_eq_same _ _

omit [IsSimpleGroup T] [Group.IsPerfect T] in
theorem single_mem (i : Fin a) (x : T) : single i x ∈ factor T i :=
  mem_factor.mpr fun _ hj => Pi.mulSingle_eq_of_ne hj _

variable [DecidableEq T]

def target (i : Fin a) (g : H) : Fin a :=
  ((List.finRange a).find? fun j => decide (δ g⁻¹ (single i t) j ≠ 1)).getD i

include ht in
theorem moves (i : Fin a) (g : H) : Simple.Moves (δ g⁻¹) i (target δ t i g) := by
  obtain ⟨j,hj⟩ := exists_moves (δ g⁻¹) i
  have hm := (hj _).mp (single_mem i t)
  have hn : δ g⁻¹ (single i t) ≠ 1 := by
    rw [map_ne_one_iff _ (δ g⁻¹).injective]
    exact fun he => ht ((single_apply i t).symm.trans (congrFun he i))
  unfold target
  cases he : (List.finRange a).find? (fun l => decide (δ g⁻¹ (single i t) l ≠ 1)) with
  | none =>
    exact False.elim (List.find?_eq_none.mp he j (List.mem_finRange j)
      (decide_eq_true (factor_nontrivial_at hm hn)))
  | some l =>
    have hmoved := List.find?_some he
    have hl : δ g⁻¹ (single i t) l ≠ 1 := of_decide_eq_true hmoved
    have hlj : l = j := by_contra fun h => hl (mem_factor.mp hm l h)
    subst l
    exact hj

def parents : RightAction H (Fin a) where
  act := target δ t
  act_one i := by
    apply (moves δ t ht i 1).unique
    rw [inv_one,map_one]
    exact fun _ => Iff.rfl
  act_mul i g h := by
    apply (moves δ t ht i (g * h)).unique
    rw [mul_inv_rev,map_mul]
    exact (moves δ t ht i g).mul (moves δ t ht _ h)

def entry (i : Fin a) (g : H) : T →* T :=
  (Pi.evalMonoidHom (fun _ => T) (target δ t i g)).comp
    ((δ g⁻¹).toMonoidHom.comp (single i))

include ht in
theorem evaluate (i : Fin a) (g : H) (f : Fin a → T) :
    entry δ t i g (f i) = δ g⁻¹ f (target δ t i g) :=
  (moves δ t ht i g).coordinate_eq (single i (f i)) f (single_apply _ _)

include ht in
theorem entry_mul (i : Fin a) (g h : H) (x : T) :
    entry δ t i (g * h) x = entry δ t (target δ t i g) h (entry δ t i g x) := by
  have he : target δ t i (g * h) = target δ t (target δ t i g) h :=
    (parents δ t ht).act_mul i g h
  change δ (g * h)⁻¹ (single i x) (target δ t i (g * h)) =
    entry δ t (target δ t i g) h (δ g⁻¹ (single i x) (target δ t i g))
  rw [he,evaluate δ t ht,mul_inv_rev,map_mul,MulAut.mul_apply]

include ht in
theorem entry_one (i : Fin a) (x : T) : entry δ t i 1 x = x := by
  have he : target δ t i 1 = i := (parents δ t ht).act_one i
  change δ (1 : H)⁻¹ (single i x) (target δ t i 1) = x
  rw [he,inv_one,map_one]
  exact single_apply i x

end GI.Tables.Label.Factors
