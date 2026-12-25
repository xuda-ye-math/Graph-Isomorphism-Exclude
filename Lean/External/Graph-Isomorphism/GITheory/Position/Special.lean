module

public import GITheory.Position.Child

@[expose] public section

/-!
# The five-child bound at a special mark

The support estimate is simultaneous across all marked nodes. The
subgroup V is selected once for a given nonabelian composition factor.
-/

noncomputable section
namespace GI.Position

universe u v w z

structure Special {S : Type u} {X : Type v} [Group S] {D : Slots S X}
    (R : LocalAction.{u,v,w} D) (O : Observation.{u,z} S) (U : Finset X) where
  Y : Type v
  letters : Fintype Y
  dec : DecidableEq Y
  degree : 7 ≤ Nat.card Y
  action : O.C →* Equiv.Perm Y
  full : alternatingGroup Y ≤ action.range
  faithful : action.ker ≤ O.act.ker
  child : Y → Finset X
  d : ℕ
  size : ∀ y, (child y).card = d
  small : d < Nat.card Y - 1
  covers : ∀ x ∈ U, ∃ y, x ∈ child y
  stable : ∀ (g : O.C) y, action g y = y →
    ∀ x, R.move g.val x ∈ child y ↔ x ∈ child y
  order : ∀ y, ∀ x ∈ child y, Nat.card (R.atSlot x).Q < altSize (Nat.card Y - 1)

attribute [instance] Special.letters Special.dec

namespace Lift

variable {S T : Type*} [Group S] [Group T] [Finite S] {B : Subgroup S} {p : B →* T}
  (L : Lift p) (V : Subgroup T)

abbrev into : L.J →* S := B.subtype.comp L.J.subtype

def part : Subgroup S := (over L.surjective V).map L.into

theorem part_le : L.part V ≤ L.J.map B.subtype := by
  rw [part, into, ← Subgroup.map_map]
  exact Subgroup.map_mono (Subgroup.map_subtype_le _)

theorem part_perfect [Group.IsPerfect V] : Group.IsPerfect (L.part V) := by
  have := over_perfect L.surjective V
  exact perfect_map _ _

theorem part_escapes (hne : V ≠ ⊥) : ¬ L.part V ≤ p.ker.map B.subtype := by
  rw [part, into, ← Subgroup.map_map, Subgroup.map_le_map_iff_of_injective B.subtype_injective]
  intro h
  have he : over L.surjective V ≤ L.proj.ker :=
    fun x hx => h (Subgroup.mem_map_of_mem L.J.subtype hx)
  have hb := (Subgroup.map_eq_bot_iff _).mpr he
  exact hne ((over_image L.surjective V).symm.trans hb)

end Lift

namespace Special

variable {S : Type u} {X : Type v} [Group S] [Fintype X] [DecidableEq X]
    {D : Slots S X} {R : LocalAction D} {O : Observation S} {U : Finset X}
    (N : Special R O U) {T : Type u} [Group T] [Finite S] [IsSimpleGroup T] [Group.IsPerfect T]
    {B : Subgroup S} {p : B →* T} (L : Lift p) {V : Subgroup T} [Group.IsPerfect V]

theorem support_in (hB : B.IsSubnormal) (h : O.reads L) (hf : Five.{u,v} V) :
    ∃ s : Finset N.Y, s.card ≤ 5 ∧ D.support (L.part V) ∩ U ⊆ s.biUnion N.child := by
  obtain ⟨e,he⟩ := O.alternating L hB h ((show 5 ≤ 7 by decide).trans N.degree)
    N.action N.full N.faithful
  obtain ⟨s,hs,hsupp⟩ := hf N.Y N.degree e
  refine ⟨s,hs,?_⟩
  intro x hx
  obtain ⟨hx',hu⟩ := Finset.mem_inter.mp hx
  obtain ⟨y,hy⟩ := N.covers x hu
  refine Finset.mem_biUnion.mpr ⟨y,?_,hy⟩
  by_contra hn
  have hv (a) (ha : a ∈ V) : (e a).val y = y :=
    Equiv.Perm.notMem_support.mp fun hmem => hn (hsupp a ha hmem)
  apply D.mem_support.mp hx'
  apply R.child_inactive L.surjective L.into N.degree e y hv (N.child y) _ _
    (N.order y) x hy
  · intro g hg
    rw [he] at hg
    exact N.stable _ _ hg
  · rw [N.size]
    exact N.small

theorem five (hB : B.IsSubnormal) (h : O.reads L) (hf : Five.{u,v} V) :
    (D.support (L.part V) ∩ U).card ≤ 5 * N.d := by
  obtain ⟨s,hs,he⟩ := N.support_in L hB h hf
  apply (Finset.card_le_card he).trans
  apply Finset.card_biUnion_le.trans
  simp only [N.size, Finset.sum_const, smul_eq_mul]
  exact Nat.mul_le_mul_right N.d hs

end Special
end GI.Position
