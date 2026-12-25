module

public import GITheory.Vector.Source.Selection.Skipped.Star
public import GITheory.Group.Height.Extension
public import Mathlib.Data.Fintype.BigOperators

@[expose] public section

/-!
# Retention of composition factors with their isomorphism types

The same part of the joint kernel is removed from both endpoints of
each active layer. Thus each layer contributes all its simple factors
in the joint image. Removing the selected normal product cancels only
the corresponding multiplicities. The calculation works for arbitrary
multiset weights, including the full isomorphism class of each factor.
-/

namespace GI.Vector.Source.Selection.Series

variable {α : Type*} (w : Height.Weight.{0} (Multiset α))

private theorem pi_weight {J : Type} [Fintype J] (T : J → Type)
    [∀ j, Group (T j)] [∀ j, Finite (T j)] :
    w.total (∀ j, T j) = ∑ j, w.total (T j) := by
  classical
  rcases isEmpty_or_nonempty J with h | h
  · rw [w.total_zero]
    simp
  let i := Classical.choice h
  let e : (∀ j, T j) ≃* T i × (∀ j : {j // j ≠ i}, T j.val) :=
    { Equiv.piSplitAt i T with map_mul' := fun _ _ => rfl }
  rw [w.total_congr e,w.prod,Fintype.sum_eq_add_sum_subtype_ne (fun j => w.total (T j)) i,
    pi_weight (fun j : {j // j ≠ i} => T j.val)]
termination_by Nat.card J
decreasing_by exact Finite.card_subtype_lt (not_not.mpr rfl)

private theorem power_weight (T : Type) [Group T] [Finite T] [IsSimpleGroup T] (n : ℕ) :
    w.total (Fin n → T) = n • w.get T := by
  rw [pi_weight w (fun _ : Fin n => T),Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,w.total_simple]

variable {G I : Type} [Group G] [Finite G] [LinearOrder I]
    (C : Series G I) {A S : Finset I}

private theorem image_weight {K : Type} [Group K] [Finite K] (p : G →* K)
    (L : Subgroup G) :
    w.total L = w.total (L ⊓ p.ker : Subgroup G) + w.total (L.map p) := by
  have he : (p.subgroupMap L).ker = (L ⊓ p.ker : Subgroup G).subgroupOf L := by
    ext x
    rw [MonoidHom.mem_ker,Subgroup.mem_subgroupOf,Subgroup.mem_inf]
    exact ⟨fun h => ⟨x.property,congrArg Subtype.val h⟩,fun h => Subtype.ext h.2⟩
  rw [w.surjection _ (p.subgroupMap_surjective L),he,
    w.total_congr (Subgroup.subgroupOfEquivOfLe inf_le_left)]

private theorem normal_weight {K L : Subgroup G} [K.Normal] (h : K ≤ L) :
    w.total K ≤ w.total L := by
  rw [w.quotient (K.subgroupOf L),w.total_congr (Subgroup.subgroupOfEquivOfLe h)]
  exact Multiset.le_add_right _ _

theorem layer_weight (i : I) :
    w.total (C.upper i) = w.total (C.lower i) + C.r i • w.get (C.T i) := by
  have he : (C.project i).ker = (C.lower i).subgroupOf (C.upper i) := by
    ext x
    exact C.project_ker i x
  rw [w.surjection _ (C.onto i),he,
    w.total_congr (Subgroup.subgroupOfEquivOfLe (C.chief i).strict.le),power_weight]

theorem joint_weight (h : C.Greedy A S) (i : I) (hi : i ∈ A) :
    w.total ((C.upper i).map (C.joint S).rangeRestrict) =
      w.total ((C.lower i).map (C.joint S).rangeRestrict) + C.r i • w.get (C.T i) := by
  have he : C.upper i ⊓ (C.joint S).rangeRestrict.ker =
      C.lower i ⊓ (C.joint S).rangeRestrict.ker := by
    rw [MonoidHom.ker_rangeRestrict]
    exact le_antisymm (le_inf (C.detects h i hi) inf_le_right)
      (inf_le_inf (C.chief i).strict.le le_rfl)
  have hL := C.layer_weight w i
  rw [image_weight w (C.joint S).rangeRestrict (C.upper i),
    image_weight w (C.joint S).rangeRestrict (C.lower i),he,add_assoc] at hL
  exact add_left_cancel hL

theorem active_weight (h : C.Greedy A S) :
    ∑ i ∈ A, C.r i • w.get (C.T i) ≤ w.total (C.P S) := by
  let p := (C.joint S).rangeRestrict
  suffices aux : ∀ B : Finset I, B ⊆ A → ∀ L : Subgroup (C.P S),
      (∀ i ∈ B, (C.upper i).map p ≤ L) →
      ∑ i ∈ B, C.r i • w.get (C.T i) ≤ w.total L by
    exact (aux A (Finset.Subset.refl _) ⊤ (fun _ _ => le_top)).trans
      (w.total_congr Subgroup.topEquiv).le
  intro B
  induction B using Finset.induction_on_max with
  | empty =>
    intro _ L _
    rw [Finset.sum_empty]
    exact Multiset.zero_le _
  | insert i B hmax ih =>
    intro hB L hL
    have hi : i ∉ B := fun hx => (hmax i hx).false
    have hs := ih (fun j hj => hB (Finset.mem_insert_of_mem hj)) ((C.lower i).map p)
      (fun j hj => Subgroup.map_mono (C.before j i (hmax j hj)))
    have : ((C.upper i).map p).Normal := (C.upperNormal i).map _ (C.joint S).rangeRestrict_surjective
    rw [Finset.sum_insert hi,add_comm]
    apply le_trans _ (normal_weight w (hL i (Finset.mem_insert_self _ _)))
    rw [C.joint_weight w h i (hB (Finset.mem_insert_self _ _))]
    exact add_le_add hs le_rfl

omit [Finite G] in
theorem selected_weight (h : C.Greedy A S) :
    w.total (C.D S) = ∑ i ∈ S, C.r i • w.get (C.T i) := by
  rw [w.total_congr (C.productEquiv h),pi_weight,
    ← Finset.sum_attach S (fun i => C.r i • w.get (C.T i)),Finset.univ_eq_attach]
  exact Finset.sum_congr rfl fun i _ => power_weight w (C.T i) (C.r i)

theorem skipped_weight (h : C.Greedy A S) :
    ∑ i ∈ A \ S, C.r i • w.get (C.T i) ≤ w.total (C.P S ⧸ C.D S) := by
  have ha := C.active_weight w h
  rw [w.quotient (C.D S),C.selected_weight w h] at ha
  apply Multiset.le_of_add_le_add_left
  rw [add_comm,Finset.sum_sdiff h.1]
  exact ha

/-- A group's isomorphism class, expressed as a predicate on groups. -/
abbrev GroupClass := (H : Type) → Group H → Prop

def groupClass (T : Type) [Group T] : GroupClass :=
  fun H _ => Nonempty (H ≃* T)

theorem groupClass_eq {T U : Type} [Group T] [Group U] :
    groupClass T = groupClass U ↔ Nonempty (T ≃* U) := by
  constructor
  · intro h
    have he : groupClass T T inferInstance := ⟨MulEquiv.refl T⟩
    rw [h] at he
    exact he
  rintro ⟨e⟩
  funext H _
  exact propext ⟨fun ⟨d⟩ => ⟨d.trans e⟩,fun ⟨d⟩ => ⟨d.trans e.symm⟩⟩

def classWeight : Height.Weight.{0} (Multiset GroupClass) where
  get T := {groupClass T}
  congr e := congrArg (fun k => ({k} : Multiset GroupClass)) (groupClass_eq.mpr ⟨e⟩)

theorem skipped_types (h : C.Greedy A S) :
    ∑ i ∈ A \ S, C.r i • ({groupClass (C.T i)} : Multiset GroupClass) ≤
      classWeight.total (C.P S ⧸ C.D S) :=
  C.skipped_weight classWeight h

end GI.Vector.Source.Selection.Series
