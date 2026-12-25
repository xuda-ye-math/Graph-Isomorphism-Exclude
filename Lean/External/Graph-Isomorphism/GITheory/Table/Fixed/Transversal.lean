module

public import GITheory.Group.Services.FactorList

@[expose] public section

/-!
# Lifts of the elements in a small normal section

Start at the identity of the quotient by B. Apply only generators of U.
The orbit search retains the original group words as representatives.
The order bound is used for the number of rounds. The algorithm needs
decidable membership in B and does not enumerate G or the full quotient.
-/

namespace GI.Tables.Fixed

open GI.ChiefStep GI.Sift

variable {G : Type} [Group G]

structure Transversal (B U : Subgroup G) [B.Normal] where
  reps : List G
  inside : ∀ g ∈ reps, g ∈ U
  distinct : (reps.map (QuotientGroup.mk' B)).Nodup
  covers : ∀ g ∈ U, ∃ r ∈ reps, QuotientGroup.mk' B r = QuotientGroup.mk' B g

namespace Transversal

variable {B U : Subgroup G} [B.Normal] (L : Transversal B U)

abbrev Index := Fin L.reps.length

def atIndex (i : L.Index) := L.reps.get i

theorem mem (i : L.Index) : L.atIndex i ∈ U := L.inside _ (List.get_mem _ _)

def code (i : L.Index) : sectionGroup B U :=
  ⟨QuotientGroup.mk' B (L.atIndex i), L.atIndex i, L.mem i, rfl⟩

theorem injective : Function.Injective L.code := by
  intro i j h
  have h' := congrArg Subtype.val h
  have hi : i.val < (L.reps.map (QuotientGroup.mk' B)).length := by simp
  have hj : j.val < (L.reps.map (QuotientGroup.mk' B)).length := by simp
  apply Fin.ext
  apply (L.distinct.getElem_inj_iff (hi := hi) (hj := hj)).mp
  rw [List.getElem_map, List.getElem_map]
  exact h'

theorem surjective : Function.Surjective L.code := by
  rintro ⟨_, g, hg, rfl⟩
  obtain ⟨r, hr, he⟩ := L.covers g hg
  obtain ⟨i, rfl⟩ := List.get_of_mem hr
  exact ⟨i, Subtype.ext he⟩

theorem length : L.reps.length = Nat.card (sectionGroup B U) := by
  simpa only [Index, Nat.card_fin] using Nat.card_eq_of_bijective L.code
    ⟨L.injective, L.surjective⟩

theorem positive : 1 ≤ L.reps.length := by
  obtain ⟨r, hr, _⟩ := L.covers _ U.one_mem
  exact List.length_pos_of_mem hr

def right (B : Subgroup G) [B.Normal] : RightAction G (G ⧸ B) where
  act x g := x * (QuotientGroup.mk' B) g
  act_one x := by rw [map_one, mul_one]
  act_mul x g h := by rw [map_mul, mul_assoc]

theorem right_one (g : G) : (right B).act 1 g = QuotientGroup.mk' B g := one_mul _

variable (s : List G) (hs : listGroup s = U)

include hs in
theorem covered_by_section (g : G) (hg : g ∈ listGroup s) :
    ∃ i : sectionGroup B U, i.val = (right B).act 1 g :=
  ⟨⟨_, g, hs ▸ hg, rfl⟩, (right_one g).symm⟩

def list (B : Subgroup G) [B.Normal] [DecidablePred (· ∈ B)] (s : List G) (cap : ℕ) :=
  stages (right B) 1 s cap

variable [Finite G] [DecidablePred (· ∈ B)] (cap : ℕ)

include hs in
theorem list_length : (list B s cap).length ≤ Nat.card (sectionGroup B U) := by
  rw [list, ← reached_card]
  exact reached_bound _ _ _ (sectionGroup B U).subtype (covered_by_section s hs) _

def build (hb : Nat.card (sectionGroup B U) ≤ cap) : Transversal B U where
  reps := list B s cap
  inside g hg := hs ▸ stages_inside _ _ _ _ g hg
  distinct := by
    rw [list, ← show (right B).act 1 = ⇑(QuotientGroup.mk' B) from funext right_one]
    exact stages_nodup _ _ _ _
  covers g hg := by
    have he := reached_complete (right B) 1 s (sectionGroup B U).subtype
      (covered_by_section s hs) cap hb (show g ∈ listGroup s from hs.symm ▸ hg)
    obtain ⟨r, hr, hr'⟩ := (mem_reached _ _ _).mp he
    exact ⟨r, hr, (right_one r).symm.trans (hr'.trans (right_one g))⟩

end Transversal

end GI.Tables.Fixed
