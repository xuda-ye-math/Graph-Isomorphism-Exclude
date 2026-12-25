module

public import GITheory.Abelian.Letters.Count
public import GITheory.Abelian.Letters.Reindex

@[expose] public section

/-!
# A joint bound over an arbitrary number of slots

The exact binomial count uses the product of the slotwise choices.
-/

namespace GI.Abelian.Letters

open Module

variable {R : Type*} [Ring R]

variable {I : Type*} [Fintype I] [DecidableEq I] {t : I → ℕ}

abbrev Positions (t : I → ℕ) := Σ i, Fin (t i)

def fiber (s : Finset (Positions t)) (i : I) :=
  Finset.univ.filter (fun j => (⟨i,j⟩ : Positions t) ∈ s)

theorem sigma_fiber (s : Finset (Positions t)) : Finset.univ.sigma (fiber s) = s := by
  ext ⟨i,j⟩
  simp [fiber]

theorem card_fiber (s : Finset (Positions t)) : ∑ i, (fiber s i).card = s.card := by
  rw [← Finset.card_sigma,sigma_fiber]

abbrev Rosters (t k : I → ℕ) :=
  ∀ i, ↥(Finset.univ.powersetCard (k i) : Finset (Finset (Fin (t i))))

variable {k : I → ℕ}

def selection (r : Rosters t k) := Finset.univ.sigma fun i => (r i).val

theorem selection_fiber (r : Rosters t k) (i : I) : fiber (selection r) i = (r i).val := by
  ext j
  simp [fiber,selection]

omit [DecidableEq I] in
theorem selection_card (r : Rosters t k) : (selection r).card = ∑ i, k i := by
  rw [selection,Finset.card_sigma]
  exact Finset.sum_congr rfl (fun i _ => (Finset.mem_powersetCard.mp (r i).property).2)

theorem selection_injective : Function.Injective (selection (t := t) (k := k)) := by
  intro x y he
  funext i
  apply Subtype.ext
  rw [← selection_fiber x i,← selection_fiber y i,he]

theorem card_rosters (t k : I → ℕ) :
    Fintype.card (Rosters t k) = ∏ i, (t i).choose (k i) := by
  unfold Rosters
  rw [Fintype.card_pi]
  apply Finset.prod_congr rfl
  intro i _
  rw [Fintype.card_coe,Finset.card_powersetCard,Finset.card_univ,Fintype.card_fin]

theorem perm_selection (s : Finset (Positions t)) (r : Rosters t (fun i => (fiber s i).card)) :
    ∃ f : ∀ i, Equiv.Perm (Fin (t i)),
      s.map (Equiv.sigmaCongrRight f).toEmbedding = selection r := by
  have he (i : I) := perm_of_card ((Finset.mem_powersetCard.mp (r i).property).2.symm)
  choose f hf using he
  refine ⟨f,?_⟩
  ext ⟨i,j⟩
  rw [Finset.mem_map_equiv,selection,Finset.mem_sigma,← hf i,Finset.mem_map_equiv]
  simp [fiber]

namespace Blocks

variable (B : Blocks (Positions t) R)

def Symmetric : Prop :=
  ∀ f : ∀ i, Equiv.Perm (Fin (t i)), B.Implemented (Equiv.sigmaCongrRight f)

theorem slots_bound (F : Type*) [Field F] [Algebra F R] [Module.Finite F R]
    {n : ℕ} (hn : (n : F) ≠ 0) (ha : ∀ j, B.a j ^ n = 1)
    (hb : B.Symmetric) {s : Finset (Positions t)} (hs : B.Maximal s) :
    (∏ i, (t i).choose (fiber s i).card) * 2^s.card ≤ finrank F R := by
  let k (i : I) := (fiber s i).card
  rw [← card_rosters t k]
  apply faces_bound selection B F hn ha selection_injective
  · intro r
    rw [selection_card]
    exact card_fiber s
  · intro r
    obtain ⟨f,hf⟩ := perm_selection s r
    rw [← hf]
    exact B.maximal_map _ (hb f) hs

end Blocks
end GI.Abelian.Letters
