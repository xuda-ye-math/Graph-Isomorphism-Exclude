module

public import GITheory.Position.Budget.Rows
public import GITheory.Position.Batches.Positions
public import GIModel.Table

@[expose] public section

/-!
# Moving triples of sets

The row action only uses the position permutation. The subgroup
attached to a row fixes it and is carried to the subgroup at the target
by conjugation. In particular it is normal in the row stabilizer.
-/

namespace GI.Position.BudgetTest

open WreathAction Batches

universe v
variable {S : Type*} [Group S] {A X : Type v} [Group A] (f : S →* Wreath A X)

def action : RightAction S (Row X) where
  act i g := ((subsets f).act i.1 g,(subsets f).act i.2.1 g,(subsets f).act i.2.2 g)
  act_one i := by simp
  act_mul i g h := by simp [RightAction.act_mul]

theorem size (s : Finset X) (g : S) : ((subsets f).act s g).card = s.card :=
  Finset.card_map _

theorem admissible {r : Row X} {n t : ℕ} (h : Admissible n t r) (g : S) :
    Admissible n t ((action f).act r g) := by
  simpa only [Admissible,action,← Finset.card_pos,size] using h

abbrev Eligible (X : Type*) (t : ℕ) := {r : Row X // Admissible (Nat.card X) t r}

def eligible (t : ℕ) : RightAction S (Eligible X t) where
  act r g := ⟨(action f).act r.val g,admissible f r.property g⟩
  act_one r := Subtype.ext ((action f).act_one r.val)
  act_mul r g h := Subtype.ext ((action f).act_mul r.val g h)

theorem fix_subset {I : Finset X} {g : S} (hg : ∀ i ∈ I, (f g).outer i = i) :
    (subsets f).act I g = I := by
  apply Finset.eq_of_subset_of_card_le _ (size f I g).ge
  intro i hi
  have h := (subsets_mem f I g i).mp hi
  rwa [(f g).outer.injective (hg _ h)] at h

theorem kernel_fixes {r : Row X} {g : S} (hg : g ∈ kernel f r) :
    (action f).act r g = r := by
  rw [kernel,test,Subgroup.mem_inf,lock_iff,mem_dual] at hg
  exact Prod.ext (fix_subset f (fun _ h => (hg.1 _ h).1))
    (Prod.ext (fix_subset f (fun _ h => (hg.2.1 _ h).1)) (fix_subset f hg.2.2))

theorem carry_lock {I : Finset X} {g : S}
    (hg : g ∈ (slots f).lock I) (z : S) :
    z⁻¹*g*z ∈ (slots f).lock ((subsets f).act I z) := by
  rw [Slots.mem_lock] at *
  intro i hi
  have h := (slots f).carry z⁻¹ g _ (hg _ ((subsets_mem f _ _ _).mp hi))
  change z⁻¹ * g * (z⁻¹)⁻¹ ∈ (slots f).idle ((f z⁻¹).outer ((f z).outer i)) at h
  simpa only [inv_inv,map_inv,Wreath.inv_outer,Equiv.Perm.inv_def,Equiv.symm_apply_apply] using h

theorem carry_watch {I : Finset X} {g : S}
    (hg : g ∈ watch f I) (z : S) :
    z⁻¹*g*z ∈ watch f ((subsets f).act I z) := by
  rw [mem_watch] at *
  intro i hi
  simp [hg _ ((subsets_mem f _ _ _).mp hi)]

theorem carry {r : Row X} {g : S} (hg : g ∈ kernel f r) (z : S) :
    z⁻¹*g*z ∈ kernel f ((action f).act r z) :=
  ⟨carry_lock f hg.1 z,carry_lock f hg.2.1 z,carry_watch f hg.2.2 z⟩

end GI.Position.BudgetTest
