module

public import GITheory.Group.Services.Subnormal

@[expose] public section

/-!
# A subnormal simple subgroup visible in a perfect quotient

A perfect subnormal subgroup centralizes each normal subgroup it meets
trivially. This follows by induction up the subnormal chain, applying
the Three Subgroups Lemma at every link. Consequently a simple subnormal
subgroup which survives a simple quotient of a perfect group is a
normal direct factor.
-/

namespace GI.Tables.Fixed.Component

open Subgroup

variable {G T : Type*} [Group G] [Group T] {A N K : Subgroup G}

theorem ascend [N.Normal] [Group.IsPerfect A] (hk : K.IsSubnormal)
    (hle : A ≤ K) (hc : ⁅A, N ⊓ K⁆ = ⊥) : ⁅A, N⁆ = ⊥ := by
  induction hk with
  | top => rwa [inf_top_eq] at hc
  | step K L hkl _ hk ih =>
    have hl : ⁅K, L⁆ ≤ K := le_normalizer_iff_commutator_le_left.mp
      ((normal_subgroupOf_iff_le_normalizer hkl).mp hk)
    have he : ⁅A, N ⊓ L⁆ ≤ N ⊓ K :=
      le_inf ((commutator_mono le_rfl inf_le_left).trans (commutator_le_right A N))
        ((commutator_mono hle inf_le_right).trans hl)
    have hz : ⁅⁅A, N ⊓ L⁆, A⁆ = ⊥ := by
      rw [commutator_comm]
      exact bot_unique ((commutator_mono le_rfl he).trans hc.le)
    apply ih (hle.trans hkl)
    have hw := commutator_commutator_eq_bot_of_rotate hz
      (by rw [commutator_comm (N ⊓ L) A]; exact hz)
    rwa [commutator_eq_self] at hw

theorem centralizes [N.Normal] [Group.IsPerfect A] (hs : A.IsSubnormal)
    (hd : A ⊓ N = ⊥) : ⁅A, N⁆ = ⊥ :=
  ascend hs le_rfl (by rw [inf_comm N A, hd, commutator_bot_right])

theorem simple_inf [N.Normal] [IsSimpleGroup A] (h : ¬ A ≤ N) : A ⊓ N = ⊥ := by
  have ht : N.subgroupOf A ≠ ⊤ := by
    intro he
    apply h
    intro a ha
    exact (show (⟨a,ha⟩ : A) ∈ N.subgroupOf A from he.symm ▸ mem_top _)
  have hb := (normal_subgroupOf (H := A) (N := N)).eq_bot_or_eq_top.resolve_right ht
  rw [inf_comm, ← subgroupOf_map_subtype, hb, Subgroup.map_bot]

theorem visible [Group.IsPerfect G] [IsSimpleGroup A] [IsSimpleGroup T]
    (hs : A.IsSubnormal) (p : G →* T) (hp : Function.Surjective p) (hne : ¬ A ≤ p.ker) :
    A.Normal ∧ Group.IsPerfect A := by
  have ht := ((hs.map hp).eq_bot_or_top_of_isSimpleGroup (inferInstance : IsSimpleGroup T)).resolve_left
    (mt (Subgroup.map_eq_bot_iff _).mp hne)
  have hf : Function.Surjective (p.comp A.subtype) := by
    intro y
    obtain ⟨g,hg,rfl⟩ := (show y ∈ A.map p from ht.symm ▸ mem_top _)
    exact ⟨⟨g,hg⟩, rfl⟩
  have hd := simple_inf hne
  have hi : Function.Injective (p.comp A.subtype) := by
    apply (MonoidHom.ker_eq_bot_iff _).mp
    apply bot_unique
    intro a ha
    have hz : a.val ∈ A ⊓ p.ker := ⟨a.property, ha⟩
    rw [hd, mem_bot] at hz
    exact mem_bot.mpr (Subtype.ext hz)
  let e := MulEquiv.ofBijective _ ⟨hi,hf⟩
  have : Group.IsPerfect T := Group.IsPerfect.ofSurjective hp
  have ha : Group.IsPerfect A := Group.IsPerfect.ofSurjective (f := e.symm.toMonoidHom)
    e.symm.surjective
  refine ⟨normalizer_eq_top_iff.mp (top_unique ?_), ha⟩
  have hk : p.ker ≤ normalizer (A : Set G) := by
    apply le_trans _ (centralizer_le_normalizer _)
    rw [← commutator_eq_bot_iff_le_centralizer, commutator_comm]
    exact centralizes hs hd
  intro g _
  obtain ⟨a,he⟩ := hf (p g)
  have hm : a.val⁻¹ * g ∈ p.ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, show p a.val = p g from he, inv_mul_cancel]
  simpa using (normalizer (A : Set G)).mul_mem (le_normalizer a.property) (hk hm)

end GI.Tables.Fixed.Component
