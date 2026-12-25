module

public import GITheory.Group.Semisimple.Width

@[expose] public section

/-!
# Total multiplicity for a selected list of powers

The family need not include every minimal normal subgroup. It suffices
that distinct columns centralize each other and that each is a power
of some nonabelian finite simple group.
-/

namespace GI.Linear.PrimePart

open Subgroup

variable {Q ι : Type*} [Group Q] [Finite Q] [Fintype ι] {p n : ℕ}

theorem Capped.columns (h : Capped Q p n) (hp : p.Prime)
    (U : ι → Subgroup Q) (r : ι → ℕ)
    (hc : Pairwise fun i j => U i ≤ centralizer (U j : Set Q))
    (ht : ∀ i, ∃ (T : Type*) (_ : Group T) (_ : Finite T) (_ : IsSimpleGroup T)
      (_ : Group.IsPerfect T), Nonempty (U i ≃* (Fin (r i) → T))) :
    ∑ i, r i ≤ 13 * Nat.clog 2 n := by
  classical
  choose T g f s d e using ht
  let w (i : ι) := Classical.choice (e i)
  let a (i : ι) := (U i).subtype.comp (w i).symm.toMonoidHom
  let t (j : Σ i, Fin (r i)) := MonoidHom.mulSingle (fun _ => T j.1) j.2
  let F (j : Σ i, Fin (r i)) := (a j.1).comp (t j)
  have hi : ∀ j, Function.Injective (F j) := by
    intro j
    apply (U j.1).subtype_injective.comp
    apply (w j.1).symm.injective.comp
    exact Function.LeftInverse.injective (g := fun z => z j.2) fun x => Pi.mulSingle_eq_same _ _
  have he : Pairwise fun i j => ∀ x y, Commute (F i x) (F j y) := by
    rintro ⟨i,k⟩ ⟨j,l⟩ hij x y
    by_cases h' : i = j
    · subst j
      have hne : k ≠ l := fun he => hij (he ▸ rfl)
      have hs : Commute (t ⟨i,k⟩ x) (t ⟨i,l⟩ y) := by
        show (Pi.mulSingle k x : Fin (r i) → T i) * Pi.mulSingle l y =
          Pi.mulSingle l y * Pi.mulSingle k x
        funext u
        by_cases hu : u = k
        · subst u
          simp [Pi.mulSingle_eq_of_ne hne]
        simp [Pi.mulSingle_eq_of_ne hu]
      exact hs.map (a i)
    exact (mem_centralizer_iff.mp (hc h' (show F ⟨i,k⟩ x ∈ U i from Subtype.property _))
      _ (show F ⟨j,l⟩ y ∈ U j from Subtype.property _)).symm
  have hm := h.width hp _ (Simple.product_injective F hi he)
  simpa only [Nat.card_eq_fintype_card,Fintype.card_sigma,Fintype.card_fin] using hm

end GI.Linear.PrimePart
