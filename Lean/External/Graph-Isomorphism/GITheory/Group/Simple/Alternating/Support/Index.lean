module

public import GITheory.Group.Simple.Alternating.Stabilizer
public import GITheory.Group.Simple.Subnormal
public import GITheory.Group.Simple.Partners
public import Mathlib.GroupTheory.NoncommPiCoprod

@[expose] public section

/-!
# The index pays for disjoint missing alternating groups

Pull the subgroup back to a product of copies of the simple group.
Missing every single-coordinate copy forces a factor two in the
index for each coordinate. This applies to any commuting family,
without assuming that its product homomorphism is injective.
-/

namespace GI.Simple.Support

open GI.Alternating Equiv

theorem index_of_missing {ι G T : Type*} [Fintype ι] [Group G] [Finite G]
    [Group T] [Finite T] [IsSimpleGroup T] [Group.IsPerfect T]
    (U : Subgroup G) (f : ι → T →* G)
    (hc : Pairwise fun i j => ∀ x y, Commute (f i x) (f j y))
    (hm : ∀ i, ∃ x, f i x ∉ U) : 2 ^ Nat.card ι ≤ U.index := by
  classical
  let p := MonoidHom.noncommPiCoprod f hc
  let K := U.comap p
  let q := fun i => (Pi.evalMonoidHom (fun _ : ι => T) i).comp K.subtype
  have hp : Partners q Finset.univ := by
    apply partners_of_missing
    intro i
    obtain ⟨z,hz⟩ := hm i
    refine ⟨z,?_⟩
    rintro ⟨x,hx,hh⟩
    have he : x.val = Pi.mulSingle i z := by
      funext j
      by_cases h : j = i
      · subst j
        rw [Pi.mulSingle_eq_same]
        exact hx
      rw [Pi.mulSingle_eq_of_ne h]
      exact hh j h
    have hu : p x.val ∈ U := x.property
    rw [he,MonoidHom.noncommPiCoprod_mulSingle] at hu
    exact hz hu
  have he := (order_bounds q hp (fun x h => Subtype.ext (funext h))).1
  rw [← Nat.card_fun,← K.card_mul_index] at he
  refine (Nat.le_of_mul_le_mul_left he Nat.card_pos).trans ?_
  rw [Subgroup.index_comap]
  exact (Subgroup.relIndex_le_of_le_right le_top (show U.relIndex ⊤ ≠ 0 by
    rw [Subgroup.relIndex_top_right]
    exact Subgroup.index_ne_zero_of_finite)).trans (Subgroup.relIndex_top_right U).le

variable {X : Type*} [Fintype X] [DecidableEq X] (U : Subgroup (alternatingGroup X))

def Packing (S : Finset (Finset X)) : Prop :=
  (S : Set (Finset X)).PairwiseDisjoint id ∧
  ∀ s ∈ S, s.card = 5 ∧ ¬ onLetters s ≤ U

theorem Packing.index {S : Finset (Finset X)} (h : Packing U S) : 2 ^ S.card ≤ U.index := by
  let T := alternatingGroup (Fin 5)
  have : IsSimpleGroup T := alternatingGroup.isSimpleGroup (by rw [Nat.card_fin])
  have : Group.IsPerfect T := perfect (by rw [Nat.card_fin])
  let e := fun i : S => (onLettersEquiv i.val (h.2 _ i.property).1).symm
  let f : S → T →* alternatingGroup X :=
    fun i => (onLetters i.val).subtype.comp (e i).toMonoidHom
  have hc : Pairwise fun i j => ∀ x y, Commute (f i x) (f j y) := by
    intro i j hij x y
    have hd : Disjoint i.val j.val := h.1 i.property j.property
      (fun he => hij (Subtype.ext he))
    have hd' : Disjoint (f i x).val.support (f j y).val.support := hd.mono
      (mem_onLetters.mp (e i x).property) (mem_onLetters.mp (e j y).property)
    exact Subtype.ext (Perm.disjoint_iff_disjoint_support.mpr hd').commute.eq
  have hm (i : S) : ∃ x, f i x ∉ U := by
    by_contra! ha
    apply (h.2 _ i.property).2
    intro x hx
    obtain ⟨z,hz⟩ := (e i).surjective ⟨x,hx⟩
    exact (show f i z = x from congrArg Subtype.val hz) ▸ ha z
  simpa using index_of_missing U f hc hm

end GI.Simple.Support
