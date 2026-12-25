module

public import GITheory.Abelian.Letters.Reserve

@[expose] public section

/-!
# Alternating permutations on the unused letters of one factor
-/

namespace GI.Abelian.Letters

open Equiv

variable {I : Type*} [DecidableEq I] (m : I → ℕ) (s : Finset (Positions (sizes m)))

abbrev Other (i : I) := ↥(reserve m s i)ᶜ

def otherMap (i : I) : Other m s i ↪ Fin (m i) := ⟨Subtype.val,Subtype.val_injective⟩

noncomputable def otherGroup (i : I) : alternatingGroup (Other m s i) →* Alt m :=
  (MonoidHom.mulSingle (fun i => alternatingGroup (Fin (m i))) i).comp (embed (otherMap m s i))

theorem picked_reserved (i : I) {j : Fin (sizes m i)} (hj : j ∈ fiber s i) (x : Fin 6) :
    block j x ∈ reserve m s i := by
  unfold reserve
  split
  · exact Finset.mem_univ _
  exact (mem_selected m s i j x).mpr hj

theorem skipped_other (i : I) {j : Fin (sizes m i)} (hj : j ∉ fiber s i) (x : Fin 6) :
    block j x ∈ (reserve m s i)ᶜ := by
  have h : (fiber s i).card ≠ sizes m i := by
    intro he
    have hu := Finset.eq_of_subset_of_card_le (Finset.subset_univ (fiber s i))
      (by rw [he,Finset.card_univ,Fintype.card_fin])
    exact hj (hu.symm ▸ Finset.mem_univ _)
  rw [Finset.mem_compl,reserve,ite_eq_right h,mem_selected]
  exact hj

theorem other_disjoint (i : I) {j : Positions (sizes m)} (hj : j ∈ s)
    (g : alternatingGroup (Other m s i)) (v : alternatingGroup (Fin 6)) :
    Commute (otherGroup m s i g) (place m j v) := by
  obtain ⟨a,j⟩ := j
  by_cases h : i = a
  · subst a
    have hf : j ∈ fiber s i := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩
    have hd (x : Other m s i) (y : Fin 6) : otherMap m s i x ≠ block j y := by
      intro he
      change x.val = block j y at he
      exact (Finset.mem_compl.mp x.property) (he.symm ▸ picked_reserved m s i hf y)
    exact (embed_disjoint _ _ hd g v).map
      (MonoidHom.mulSingle (fun i => alternatingGroup (Fin (m i))) i)
  exact Pi.mulSingle_commute h _ _

def skippedMap (i : I) {j : Fin (sizes m i)} (hj : j ∉ fiber s i) : Fin 6 ↪ Other m s i where
  toFun x := ⟨block j x,skipped_other m s i hj x⟩
  inj' _ _ h := (block j).injective (congrArg Subtype.val h)

theorem other_embedded (i : I) {j : Fin (sizes m i)} (hj : j ∉ fiber s i)
    (g : alternatingGroup (Fin 6)) :
    otherGroup m s i (embed (skippedMap m s i hj) g) = place m ⟨i,j⟩ g := by
  rw [otherGroup,MonoidHom.comp_apply,embed_comp]
  rfl

end GI.Abelian.Letters
