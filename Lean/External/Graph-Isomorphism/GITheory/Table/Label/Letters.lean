module

public import GITheory.Table.Label.Decode
public import GITheory.Table.Label.Moving

@[expose] public section

/-!
# Natural letters of a direct power of alternating groups

The factor permutation and all local relabelings are computed by
finite searches. On inner automorphisms every factor is fixed and
the letter permutation is even.
-/

namespace GI.Tables.Label.Letters

open Equiv GI.Tables.Label.Columns GI.Tables.Label.Decode

variable {H : Type} [Group H] {a v : ℕ} (hv : 7 ≤ v)

def marker : Alt v :=
  let i : Fin v := ⟨0,by omega⟩
  let j : Fin v := ⟨1,by omega⟩
  let k : Fin v := ⟨2,by omega⟩
  ⟨_, (Perm.isThreeCycle_swap_mul_swap_same (show i ≠ j from by unfold i j; simp)
    (show i ≠ k from by unfold i k; simp) (show j ≠ k from by unfold j k; simp)).mem_alternatingGroup⟩

theorem marker_ne : marker hv ≠ 1 := by
  have he : (marker hv).val.IsThreeCycle := by
    unfold marker
    dsimp only
    apply Perm.isThreeCycle_swap_mul_swap_same <;> simp
  exact fun h => he.ne_one (congrArg Subtype.val h)

variable [IsSimpleGroup (Alt v)] [Group.IsPerfect (Alt v)]
    (δ : H →* MulAut (Fin a → Alt v))

abbrev next (i : Fin a) (g : H) := Factors.target δ (marker hv) i g

abbrev parents := Factors.parents δ (marker hv) (marker_ne hv)

def letter (i : Fin a) (g : H) : Perm (Fin v) :=
  decode hv (Factors.transport δ (marker hv) (marker_ne hv) i g)

theorem letter_mul (i : Fin a) (g h : H) :
    letter hv δ i (g * h) = letter hv δ (next hv δ i g) h * letter hv δ i g := by
  rw [letter,Factors.transport_mul,map_mul]
  rfl

theorem letter_one (i : Fin a) : letter hv δ i 1 = 1 := by
  rw [letter,Factors.transport_one,map_one]

theorem letter_correct (i : Fin a) (g : H) :
    MulAut.conjNormal (letter hv δ i g) =
      Factors.transport δ (marker hv) (marker_ne hv) i g :=
  Decode.right hv _

theorem letter_inner (g : H) (y : Fin a → Alt v) (he : δ g = MulAut.conj y) (i : Fin a) :
    letter hv δ i g = (y i).val⁻¹ := by
  rw [letter,Factors.transport_inner _ _ _ g y he,← MulAut.conjNormal_val,decode_conj]
  rfl

def points : RightAction H (Fin (a * v)) where
  act y g := tag (next hv δ (column y) g) (letter hv δ (column y) g (point y))
  act_one y := by
    rw [letter_one,Perm.one_apply,show next hv δ (column y) 1 = column y from
      (parents hv δ).act_one _,tag_point]
  act_mul y g h := by
    rw [letter_mul,Perm.mul_apply,column_tag,point_tag,show next hv δ (column y) (g * h) =
      next hv δ (next hv δ (column y) g) h from (parents hv δ).act_mul _ _ _]

theorem points_tag (i : Fin a) (x : Fin v) (g : H) :
    (points hv δ).act (tag i x) g = tag (next hv δ i g) (letter hv δ i g x) := by
  simp only [points,column_tag,point_tag]

theorem points_inner (g : H) (y : Fin a → Alt v) (he : δ g = MulAut.conj y)
    (i : Fin a) (x : Fin v) :
    (points hv δ).act (tag i x) g = tag i ((y i).val⁻¹ x) := by
  rw [points_tag,letter_inner hv δ g y he]
  exact congrArg (fun j => tag j _) (Factors.target_inner δ (marker hv) (marker_ne hv) g y he i)

def layer : Layer (points hv δ) (parents hv δ) where
  parent := column
  covers i := ⟨tag i (⟨0,by omega⟩ : Fin v),column_tag _ _⟩
  respects _ _ := column_tag _ _

theorem short (i : Fin a) : ((layer hv δ).children i).points.length ≤ v := by
  rw [Layer.fiber_length]
  apply le_trans _ (Fintype.card_fin v).le
  rw [← Finset.card_univ]
  apply Finset.card_le_card_of_injOn point (fun _ _ => Finset.mem_univ _)
  intro x hx y hy he
  have hx' : column x = i := (Finset.mem_filter.mp hx).2
  have hy' : column y = i := (Finset.mem_filter.mp hy).2
  exact (tag_point x).symm.trans ((congrArg₂ tag (hx'.trans hy'.symm) he).trans (tag_point y))

end GI.Tables.Label.Letters
