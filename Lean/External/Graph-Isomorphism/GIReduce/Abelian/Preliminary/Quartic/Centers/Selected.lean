module

public import GIReduce.Abelian.Preliminary.Cover.Selection

@[expose] public section

/-!
# Reading the selected family from the chart lists

The choice of a suitable family is needed only in proofs. The actual
family is the image of the local list at each coordinate.
-/

namespace GI.Abelian.Preliminary.Cover.Chart.Valid

open GI.Service GI.Faithful Subgroup

variable {H : Type} {Q I : Type*} [Group H] [Group Q] [DecidableEq I] [DecidableEq H]
    {n : ℕ} {C : Chart H Q I n} {G : Type*} [Group G]
    {K : I → Type} [∀ i, Group (K i)]
    {q : H →* G} {π : G →* Q} {e : π.ker ≃* (∀ i, K i)} (h : C.Valid q π e)

def selectedRows (i : I) : Subgroup (K i) :=
  (listGroup (C.localList i)).map (h.entry i)

variable [∀ i, Finite (K i)]

theorem selectedRows_eq {E : ∀ i, Subgroup (K i)} [∀ i, (E i).Normal]
    (ha : ∀ i, Heavy.Accept (E i)) : h.selectedRows = E := by
  funext i
  rw [selectedRows,h.local_eq ha i,map_comap_eq_self_of_surjective (h.entry_onto i)]

variable (hs : C.selected = true) (equiv : ∀ i j, Nonempty (K i ≃* K j))
include hs equiv

theorem selectedRows_characteristic (i : I) : (h.selectedRows i).Characteristic := by
  obtain ⟨E,hE,ha⟩ := h.accepted hs equiv
  rw [h.selectedRows_eq ha]
  exact hE i

theorem selectedRows_accepted (i : I) :
    letI := h.selectedRows_characteristic hs equiv
    Heavy.Accept (h.selectedRows i) := by
  obtain ⟨E,_,ha⟩ := h.accepted hs equiv
  have transport (A B : Subgroup (K i)) [A.Normal] [B.Normal] (eq : A = B)
      (a : Heavy.Accept A) : Heavy.Accept B := by
    subst B
    exact a
  let := h.selectedRows_characteristic hs equiv
  exact transport (E i) (h.selectedRows i) (congrFun (h.selectedRows_eq ha) i).symm (ha i)

end GI.Abelian.Preliminary.Cover.Chart.Valid
