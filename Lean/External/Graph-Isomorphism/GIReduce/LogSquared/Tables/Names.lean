module

public import GIReduce.LogSquared.Tables.Projection
public import GITheory.Table.Subset.Choices

@[expose] public section

/-!
# Subsets and marked subsets of the factor names

At level j a mark specifies the factor restored in moving from
a j-element set to a (j+1)-element set. Both projections are onto.
-/

set_option autoImplicit false
namespace GI.LogSquared.Star
open GI.Faithful GI.Tables GI.Tables.Fixed GI.Vector.Homogeneous.Terminal

variable {G L X Y : Type} [Group G] [Group L] {n : ℕ}
    {ρ : RightAction G (Fin n)}

namespace Flags
variable {k j : ℕ} (τ : RightAction G (Fin k))

abbrev Name (k j : ℕ) := {I : Finset (Fin k) // I.card = j}
abbrev Mark (k j : ℕ) := {p : Name k (j+1) × Fin k // p.2 ∈ p.1.val}

def upper (z : Mark k j) := z.val.1
def slot (z : Mark k j) := z.val.2
def lower (z : Mark k j) : Name k j :=
  ⟨(upper z).val.erase (slot z),by
    rw [Finset.card_erase_of_mem (show slot z ∈ (upper z).val from z.property),
      (upper z).property,Nat.add_sub_cancel]⟩

theorem upper_onto : Function.Surjective (upper (k := k) (j := j)) := by
  intro I
  obtain ⟨i,hi⟩ := Finset.card_pos.mp (show 0 < I.val.card by rw [I.property]; omega)
  exact ⟨⟨(I,i),hi⟩,rfl⟩

theorem lower_onto (hj : j < k) : Function.Surjective (lower (k := k) (j := j)) := by
  intro I
  have he : I.val.card < (Finset.univ : Finset (Fin k)).card := by
    rw [I.property,Finset.card_univ,Fintype.card_fin]
    exact hj
  obtain ⟨i,_,hi⟩ := Finset.exists_mem_notMem_of_card_lt_card he
  let J : Name k (j+1) := ⟨insert i I.val,by rw [Finset.card_insert_of_notMem hi,I.property]⟩
  exact ⟨⟨(J,i),Finset.mem_insert_self _ _⟩,Subtype.ext (Finset.erase_insert hi)⟩

def nameAction (j : ℕ) : RightAction G (Name k j) where
  act I g := ⟨(Subset.action τ).act I.val g,(Subset.card_act _ _ _).trans I.property⟩
  act_one I := Subtype.ext ((Subset.action τ).act_one I.val)
  act_mul I g h := Subtype.ext ((Subset.action τ).act_mul I.val g h)

def markAction (j : ℕ) : RightAction G (Mark k j) where
  act z g := ⟨((nameAction τ (j+1)).act (upper z) g,τ.act (slot z) g),
    Subset.act_mem τ z.property g⟩
  act_one _ := Subtype.ext (Prod.ext ((nameAction τ (j+1)).act_one _) (τ.act_one _))
  act_mul _ g h := Subtype.ext
    (Prod.ext ((nameAction τ (j+1)).act_mul _ g h) (τ.act_mul _ g h))

theorem lower_move (z : Mark k j) (g : G) :
    lower ((markAction τ j).act z g) = (nameAction τ j).act (lower z) g := by
  apply Subtype.ext
  change ((Subset.action τ).act (upper z).val g).erase (τ.act (slot z) g) =
    (Subset.action τ).act ((upper z).val.erase (slot z)) g
  ext i
  rw [Finset.mem_erase,Subset.mem_act,Subset.mem_act]
  constructor
  · rintro ⟨h,x,hx,rfl⟩
    exact ⟨x,Finset.mem_erase.mpr ⟨fun he => h (congrArg (fun v => τ.act v g) he),hx⟩,rfl⟩
  rintro ⟨x,hx,rfl⟩
  obtain ⟨hne,hx⟩ := Finset.mem_erase.mp hx
  exact ⟨fun he => hne ((τ.actEquiv g).injective he),x,hx,rfl⟩

theorem mark_fixed (J : Subgroup G) (ht : J ≤ τ.toPerm.ker) (j : ℕ) :
    J ≤ (markAction τ j).toPerm.ker := by
  intro g hg
  have he := (τ.ker_iff_fixed g).mp (ht hg)
  apply ((markAction τ j).ker_iff_fixed g).mpr
  intro z
  refine Subtype.ext (Prod.ext (Subtype.ext ?_) (he (slot z)))
  change (Subset.action τ).act (upper z).val g = (upper z).val
  ext i
  simp only [Subset.mem_act,he,exists_eq_right]

end Flags
end GI.LogSquared.Star
