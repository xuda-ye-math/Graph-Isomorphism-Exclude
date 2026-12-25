module

public import GITheory.Table.Label.Kernel
public import GITheory.Table.Label.Marks

@[expose] public section

/-!
# Orientation labels for natural alternating factors

Attach two points to each alternating factor. The action carries its
index to the new index and switches its two points precisely on an
odd relabeling. Fixing the orientation points forces the automorphism
of the product to be inner. The marked letters then test the row
stabilizer within that product.
-/

namespace GI.Tables.Label.Letters

open Equiv Columns Decode

def signCode : ℤˣ ≃ Fin 2 where
  toFun u := if u = 1 then 0 else 1
  invFun i := if i = 0 then 1 else -1
  left_inv u := by rcases Int.units_eq_one_or u with rfl|rfl <;> decide
  right_inv := by decide

variable {H : Type} [Group H] {a v : ℕ} [IsSimpleGroup (Alt v)] [Group.IsPerfect (Alt v)]
    (hv : 7 ≤ v) (δ : H →* MulAut (Fin a → Alt v))

def signed : RightAction H (Fin (a * 2)) where
  act y g := tag (next hv δ (column y) g)
    (signCode (Perm.sign (letter hv δ (column y) g) * signCode.symm (point y)))
  act_one y := by
    rw [letter_one,map_one,one_mul,signCode.apply_symm_apply,
      show next hv δ (column y) 1 = column y from (parents hv δ).act_one _,tag_point]
  act_mul y g h := by
    rw [letter_mul,map_mul Perm.sign,column_tag,point_tag,signCode.symm_apply_apply,mul_assoc,
      show next hv δ (column y) (g * h) =
        next hv δ (next hv δ (column y) g) h from (parents hv δ).act_mul _ _ _]

theorem signed_tag (i : Fin a) (u : ℤˣ) (g : H) :
    (signed hv δ).act (tag i (signCode u)) g =
      tag (next hv δ i g) (signCode (Perm.sign (letter hv δ i g) * u)) := by
  simp only [signed,column_tag,point_tag,signCode.symm_apply_apply]

theorem even_iff (g : H) :
    g ∈ (signed hv δ).toPerm.ker ↔ ∃ y : Fin a → Alt v, δ g = MulAut.conj y := by
  rw [(signed hv δ).ker_iff_fixed]
  constructor
  · intro h
    have he (i : Fin a) : next hv δ i g = i ∧ Perm.sign (letter hv δ i g) = 1 := by
      have hh := h (tag i (signCode 1))
      rw [signed_tag,mul_one] at hh
      have hj := finProdFinEquiv.injective hh
      exact ⟨congrArg Prod.fst hj,signCode.injective (congrArg Prod.snd hj)⟩
    let f (i : Fin a) : Alt v := ⟨letter hv δ i g,Perm.mem_alternatingGroup.mpr (he i).2⟩
    exact ⟨f⁻¹,inner_of_letters hv δ g f⁻¹ (fun i => (he i).1)
      (fun i => (inv_inv (letter hv δ i g)).symm)⟩
  rintro ⟨y,hy⟩ z
  obtain ⟨i,x,rfl⟩ := exists_tag z
  obtain ⟨u,rfl⟩ := signCode.surjective x
  rw [signed_tag,letter_inner hv δ g y hy,map_inv,
    Perm.mem_alternatingGroup.mp (y i).property,inv_one,one_mul]
  exact congrArg (fun j => tag j _) (Factors.target_inner δ (marker hv) (marker_ne hv) g y hy i)

theorem detects (U : Subgroup (Fin a → Alt v)) [DecidablePred (· ∈ U)] (g : H)
    (hs : g ∈ (signed hv δ).toPerm.ker)
    (hm : g ∈ (points hv δ).atPoints (Marks.marked U)) :
    ∃ y ∈ U, δ g = MulAut.conj y := by
  obtain ⟨y,hy⟩ := (even_iff hv δ g).mp hs
  exact ⟨y,Marks.detect U hv δ g y hy hm,hy⟩

def orientations : Layer (signed hv δ) (parents hv δ) where
  parent := column
  covers i := ⟨tag i (0 : Fin 2),column_tag _ _⟩
  respects _ _ := column_tag _ _

theorem two_points (i : Fin a) : ((orientations hv δ).children i).points.length ≤ 2 := by
  rw [Layer.fiber_length]
  apply le_trans _ (Fintype.card_fin 2).le
  rw [← Finset.card_univ]
  apply Finset.card_le_card_of_injOn point (fun _ _ => Finset.mem_univ _)
  intro x hx y hy he
  have hx' : column x = i := (Finset.mem_filter.mp hx).2
  have hy' : column y = i := (Finset.mem_filter.mp hy).2
  exact (tag_point x).symm.trans ((congrArg₂ tag (hx'.trans hy'.symm) he).trans (tag_point y))

end GI.Tables.Label.Letters
