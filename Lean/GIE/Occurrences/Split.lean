module

public import GIE.Occurrences.Numbered

@[expose] public section

/-! # Every required map survives the simultaneous split -/

noncomputable section
namespace GIE.Occurrences

open GIE.Closure Equiv

variable {n m : ℕ} {X Y Z : Type} {f : Fin n → X} {g : Fin m → Y}

open GI GI.FiniteAlgebra.Transport

variable {g : Fin n → X} {H : Type} [Group H] {t : ℕ}

theorem smaller {K J : Subgroup H} (e : J ≤ K) (h : GammaHat t K) : GammaHat t J :=
  GammaHat.of_injective (Subgroup.inclusion e) (Subgroup.inclusion_injective e) h

namespace Family

variable {π : H →* Perm X} (a : Family f g π)

def raw (t : ℕ) : GeneratorCoset (Maps n) :=
  ⟨a.lifts ++ localSwaps f t,a.rep⟩

theorem contained (t : ℕ) :
    listGroup (a.raw t).generators ≤ (top f t a.act).range := by
  rw [raw,listGroup_append]
  apply sup_le
  · rw [generated]
    rintro _ ⟨u,rfl⟩
    exact ⟨⟨(u,a.numbered u),fun i => ⟨a.value u i,a.mark_fixed t u i⟩⟩,rfl⟩
  · intro p hp
    have k := (kernel p).mp hp
    refine ⟨⟨(1,p),fun i => ⟨?_,(k i).2⟩⟩,rfl⟩
    change f (p i) = a.act 1 (f i)
    rw [map_one,Perm.one_apply,(k i).1]

def candidate (ht : 1 ≤ t) (h : GammaHat t a.K) : Candidate n t :=
  ⟨a.raw t,smaller (a.contained t)
    (GammaHat.of_surjective (top f t a.act).rangeRestrict
      (top f t a.act).rangeRestrict_surjective (cover_small ht h))⟩

theorem complete (t : ℕ) (w : H) (hw : w ∈ a.z.solutions)
    (p : Maps n) (hp : ∀ i, f (p i) = π w (g i)) :
    ∃ q ∈ (a.raw t).solutions, ∀ i, split t (fun x y => f x = f y) (q i) (p i) := by
  obtain ⟨u,hu,hx⟩ := a.up w hw
  obtain ⟨k,hk,eq⟩ := correct_small hx hp t
  refine ⟨_,?_,eq⟩
  rw [raw,GeneratorCoset.solutions,mem_rightSet,listGroup_append,← mul_assoc,mul_inv_cancel_right]
  let A := listGroup a.lifts
  let B := listGroup (localSwaps f t)
  exact Subgroup.mul_mem (A ⊔ B) ((show B ≤ A ⊔ B from le_sup_right) hk)
    ((show A ≤ A ⊔ B from le_sup_left) hu)

end Family

end GIE.Occurrences
