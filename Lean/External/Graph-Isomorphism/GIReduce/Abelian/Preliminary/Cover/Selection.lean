module

public import GIReduce.Abelian.Preliminary.Cover.Pack
public import GITheory.Abelian.Preliminary.Aggregate.Choice

@[expose] public section

/-!
# Choosing the direct branch by the computed invariant test

The branch decision depends only on the ambient row images, never on
an answer to a recursive service. For transported factors the decision
is uniform. The chosen lists assemble to the required ambient product.
-/

namespace GI.Abelian.Preliminary.Cover.Chart

open GI.Service GI.Faithful Subgroup

variable {H : Type} {Q I : Type*} [Group H] [Group Q] [DecidableEq I] [DecidableEq H]
    {n : ℕ} (C : Chart H Q I n)

def selected := C.rows.any (fun i => (C.test i).isSome)

def localList (i : I) := (C.test i).getD []

def residual := C.combine C.localList

theorem local_length (i : I) : (C.localList i).length ≤ n^2 := by
  unfold localList
  cases he : C.test i with
  | none => exact Nat.zero_le _
  | some l =>
    have h := Heavy.Compute.length _ _ _ _ he
    rwa [Fintype.card_fin] at h

variable {G : Type*} [Group G] {K : I → Type} [∀ i, Group (K i)] [∀ i, Finite (K i)]
    {q : H →* G} {π : G →* Q} {e : π.ker ≃* (∀ i, K i)}
    {C} (h : C.Valid q π e)
include h

theorem Valid.selected_iff : C.selected = true ↔ ∃ i, success (K i) := by
  rw [selected,List.any_eq_true]
  constructor
  · rintro ⟨i,_,hi⟩
    obtain ⟨l,he⟩ := Option.isSome_iff_exists.mp hi
    obtain ⟨E,_,ha,_⟩ := Heavy.Compute.lists_some _ _ _ _ (h.entry_onto i) (h.denominator_eq i) he
    exact ⟨i,E,inferInstance,ha⟩
  rintro ⟨i,E,_,ha⟩
  obtain ⟨l,he,_⟩ := (Heavy.Compute.lists_correct (C.view.restrict C.top.ker) C.kernel
    C.kernel_generated _ (h.entry_onto i) (h.denominator_eq i) E).mp ha
  exact ⟨i,C.complete i,Option.isSome_iff_exists.mpr ⟨l,he⟩⟩

theorem Valid.rejected (hs : C.selected = false) : ∀ i, ¬ success (K i) :=
  not_exists.mp (fun hex => Bool.false_ne_true (hs.symm.trans (h.selected_iff.mpr hex)))

theorem Valid.accepted (hs : C.selected = true)
    (equiv : ∀ i j, Nonempty (K i ≃* K j)) :
    ∃ E : ∀ i, Subgroup (K i), ∃ _ : ∀ i, (E i).Characteristic, ∀ i, Heavy.Accept (E i) := by
  apply (uniform equiv).resolve_left
  obtain ⟨i,hi⟩ := h.selected_iff.mp hs
  exact fun a => a i hi

variable {E : ∀ i, Subgroup (K i)} [∀ i, (E i).Normal] (ha : ∀ i, Heavy.Accept (E i))
include ha

theorem Valid.local_eq (i : I) : listGroup (C.localList i) = (E i).comap (h.entry i) := by
  obtain ⟨l,he,hl⟩ := (Heavy.Compute.lists_correct (C.view.restrict C.top.ker)
    C.kernel C.kernel_generated _ (h.entry_onto i) (h.denominator_eq i) (E i)).mp (ha i)
  rw [localList,test,he]
  exact hl

theorem Valid.residual_eq [Finite I] : listGroup C.residual = (product π e E).comap q :=
  h.combine_eq _ (h.local_eq ha)

end GI.Abelian.Preliminary.Cover.Chart
