module

public import GITheory.Abelian.Letters.Complement
public import GITheory.Abelian.Letters.Fixed

@[expose] public section

/-!
# The whole complementary alternating group fixes the image projectively

For each unused block one specified nonidentity commutator square
has a lift fixing the image. Normality gives all remaining elements
of that slot. The full-reserve case has trivial complement.
-/

namespace GI.Abelian.Letters

open Equiv

variable {I : Type*} [DecidableEq I] (m : I → ℕ) (s : Finset (Positions (sizes m)))

open scoped commutatorElement

namespace Template

variable {n : ℕ} (T : Template n) {H R : Type*} [Group H] [Ring R] (L : Lift H (Alt m) R)

noncomputable abbrev picked := ((T.system m).blocks L).op s

theorem other_commute (i : I) (g : alternatingGroup (Other m s i)) :
    Commute (L.unit (otherGroup m s i g) : R) (T.picked m s L) := by
  refine Finset.noncommProd_induction _ _ _ (Commute (L.unit (otherGroup m s i g) : R))
    (fun _ _ h k => h.mul_right k) (Commute.one_right _) ?_
  intro j hj
  have h : Commute (L.unit (otherGroup m s i g) : R) (((T.system m).blocks L).a j : R) :=
    congrArg Units.val (L.commutes (other_disjoint m s i hj g T.cycle)
      (other_disjoint m s i hj g T.flip)).eq
  exact (h.pow_right 2).sub_right (Commute.one_right _)

theorem skipped_fixed (hs : ((T.system m).blocks L).Maximal s)
    (i : I) {j : Fin (sizes m i)} (hj : j ∉ fiber s i) :
    embed (skippedMap m s i hj) (⁅T.cycle,T.flip⁆^2) ∈
      L.fixedImage (otherGroup m s i) (T.picked m s L) := by
  let k : Positions (sizes m) := ⟨i,j⟩
  have hk : k ∉ s := fun h => hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
  let x := L.rep (place m k T.cycle)
  let y := L.rep (place m k T.flip)
  refine (L.mem_fixedImage _ _ _).mpr ⟨⁅x,y⁆^2,?_,?_⟩
  · have h := ((T.system m).blocks L).marked_op hs k
    rw [ite_eq_right hk] at h
    rw [map_pow,map_commutatorElement,Units.val_pow_eq_pow_val]
    exact h.1
  · rw [map_pow,map_commutatorElement,other_embedded,map_pow,map_commutatorElement]
    rw [show L.q x = place m k T.cycle from L.section_eq _,
      show L.q y = place m k T.flip from L.section_eq _]

theorem all_fixed (hs : ((T.system m).blocks L).Maximal s) (i : I) :
    L.fixedImage (otherGroup m s i) (T.picked m s L) = ⊤ := by
  by_cases h : (fiber s i).card = sizes m i
  · apply top_unique
    intro g _
    have hg : g = 1 := by
      apply Subtype.ext
      apply Equiv.ext
      intro x
      have he : x.val ∈ (reserve m s i)ᶜ := x.property
      have hall : ∀ y : Fin (m i), y ∈ reserve m s i := by
        rw [reserve,ite_eq_left h]
        exact Finset.mem_univ
      exact (Finset.mem_compl.mp he (hall x.val)).elim
    rw [hg]
    exact Subgroup.one_mem _
  have hl := lt_of_le_of_ne (fiber_le m s i) h
  obtain ⟨j,_,hj⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show (fiber s i).card < (Finset.univ : Finset (Fin (sizes m i))).card by
      rw [Finset.card_univ,Fintype.card_fin]; exact hl)
  let e := skippedMap m s i hj
  have h6 := Nat.card_le_card_of_injective e e.injective
  rw [Nat.card_fin] at h6
  let _ := alternatingGroup.isSimpleGroup (show 5 ≤ Nat.card (Other m s i) by omega)
  apply L.fixedImage_full _ _ (T.other_commute m s L i) _ (T.skipped_fixed m s L hs i hj)
  intro he
  have hh := embed_injective e (he.trans (map_one (embed e)).symm)
  exact T.moves (congrArg Subtype.val hh)

end Template
end GI.Abelian.Letters
