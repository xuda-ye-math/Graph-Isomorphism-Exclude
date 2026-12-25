module

public import GIReduce.Bound.Ordinary.TopPrincipal.ChiefSection.Basic
public import GIReduce.Bound.Ordinary.TopPrincipal.Quartic.Effective.Entries
public import GIReduce.Position.Batches.Transversal
public import GIReduce.Table.Payload

@[expose] public section

/-!
# An ordered transversal for a chief section

Only products in the upper group and membership in the lower group
are used. The cap is the section order. Every section element is met,
so the length bound itself prevents duplicates.
-/

noncomputable section

namespace GI.Vector.Coordinates.ChiefSection.Order

open GI.ChiefStep GI.Position.Batches GI.Vector.Coordinates.Decompose.Effective

variable {G : Type} [Group G] [Finite G] (L H : Subgroup G) [L.Normal]

open scoped Classical in
def test (g : H) : Bool := decide (g.val ∈ L)

omit [Finite G] in
theorem test_ok (g : H) : test L H g = true ↔ g ∈ (project L H).ker := by
  rw [MonoidHom.mem_ker,project_kernel]
  classical
  exact decide_eq_true_iff

variable (s : List G) (hs : listGroup s = H)

def lifts : List H :=
  tails (project L H).ker (test L H) (test_ok L H) (GI.Tables.inside H s hs)
    (Nat.card (sectionGroup L H))

def elements := (lifts L H s hs).map (project L H)

omit [Finite G] in
theorem index : (project L H).ker.index = Nat.card (sectionGroup L H) := by
  rw [Subgroup.index_eq_card]
  exact Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective _ (project_onto L H)).toEquiv

theorem exact_lifts :
    (lifts L H s hs).length ≤ Nat.card (sectionGroup L H) ∧
    ∀ q, ∃ g ∈ lifts L H s hs, project L H g = q := by
  obtain ⟨lh,ch⟩ := tails_spec _ _ (test_ok L H) _ _ (GI.Tables.inside_generates H s hs)
    (index L H).le
  refine ⟨lh,fun q => ?_⟩
  obtain ⟨u,rfl⟩ := project_onto L H q
  obtain ⟨r,hr,he⟩ := ch u
  rw [MonoidHom.mem_ker,map_mul,map_inv,mul_inv_eq_one] at he
  exact ⟨r,hr,he.symm⟩

theorem listing : Listing (elements L H s hs) := by
  let _ := Fintype.ofFinite (sectionGroup L H)
  have t := exact_lifts L H s hs
  have he : ∀ x, x ∈ elements L H s hs := fun x => List.mem_map.mpr (t.2 x)
  have ho : Function.Surjective (elements L H s hs).get := fun x =>
    List.mem_iff_get.mp (he x)
  refine ⟨List.nodup_iff_injective_get.mpr ?_,he⟩
  by_contra h
  have ht := Fintype.card_lt_of_surjective_not_injective _ ho h
  rw [Fintype.card_fin,elements,List.length_map,← Nat.card_eq_fintype_card] at ht
  exact (not_lt_of_ge t.1) ht

theorem exists_reps :
    ∃ f : sectionGroup L H → H, (∀ q, project L H (f q) = q) ∧
      (elements L H s hs).map f = lifts L H s hs := by
  have t := exact_lifts L H s hs
  choose f hf hp using t.2
  refine ⟨f,hp,?_⟩
  unfold elements
  rw [List.map_map]
  have ht := (listing L H s hs).nodup
  have hi := List.inj_on_of_nodup_map (f := project L H) (l := lifts L H s hs) ht
  conv_rhs => rw [← List.map_id (lifts L H s hs)]
  apply List.map_congr_left
  intro a ha
  exact hi (hf _) ha (hp _)

end GI.Vector.Coordinates.ChiefSection.Order
