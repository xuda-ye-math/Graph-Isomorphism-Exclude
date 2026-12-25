module

public import GITheory.Group.Splitting.Balanced

@[expose] public section

/-!
# Distinct pairs in a common stabilizer orbit

For a balanced set at most half of all ordered pairs of distinct letters
survive. The bound subtracts the diagonal from every orbit before summing.
-/

namespace GI.Splitting

open Equiv MulAction Primitive
open scoped Classical

noncomputable section

variable {X : Type*} [Fintype X] [DecidableEq X] (H : Subgroup (Perm X))

def unresolved (s : Finset X) :=
  (Finset.univ : Finset X).offDiag.filter (fun p => p.2 ∈ orbit (points H s) p.1)

theorem unresolved_iff (s : Finset X) (p : X × X) :
    p ∈ unresolved H s ↔ p.1 ≠ p.2 ∧ ∃ g : H, (∀ x ∈ s, g.val x = x) ∧ g.val p.1 = p.2 := by
  simp only [unresolved,Finset.mem_filter,Finset.mem_offDiag,Finset.mem_univ,true_and,
    mem_orbit_iff]
  refine and_congr_right fun _ => ⟨?_,?_⟩
  · rintro ⟨g,hg⟩
    exact ⟨g.val,(mem_fixingSubgroup_iff H).mp g.property,hg⟩
  · rintro ⟨g,hg,he⟩
    exact ⟨⟨g,(mem_fixingSubgroup_iff H).mpr hg⟩,he⟩

theorem pair_fiber (s : Finset X) (x : X) :
    ((unresolved H s).filter fun p => p.1 = x).card + 1 ≤
    Nat.card (orbit (points H s) x) := by
  let A := orbit (points H s) x
  have ha : x ∈ A.toFinset := Set.mem_toFinset.mpr (mem_orbit_self _)
  rw [Nat.card_coe_set_eq,Set.ncard_eq_toFinset_card',← Finset.card_erase_add_one ha]
  apply Nat.add_le_add_right
  apply Finset.card_le_card_of_injOn Prod.snd
  · rintro ⟨u,v⟩ hp
    obtain ⟨hp,he⟩ := Finset.mem_filter.mp hp
    change u = x at he
    subst u
    obtain ⟨hne,hv⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_erase.mpr ⟨(Finset.mem_offDiag.mp hne).2.2.symm,
      Set.mem_toFinset.mpr hv⟩
  · intro a ha b hb he
    exact Prod.ext (((Finset.mem_filter.mp ha).2).trans (Finset.mem_filter.mp hb).2.symm) he

theorem few_pairs {s : Finset X} (hs : Balanced H s) :
    2 * (unresolved H s).card ≤ (Finset.univ : Finset X).offDiag.card := by
  rw [Finset.offDiag_card,Finset.card_univ,
      Finset.card_eq_sum_card_fiberwise (s := unresolved H s) (t := Finset.univ)
        (f := Prod.fst) (fun _ _ => Finset.mem_univ _), Finset.mul_sum]
  calc
    _ ≤ ∑ _ : X, (Fintype.card X - 1) := by
      refine Finset.sum_le_sum fun i _ => ?_
      have h := hs i
      have h' := pair_fiber H s i
      omega
    _ = _ := by rw [sum_const_card,Nat.mul_sub,mul_one]

def transport (p : X × X) (g : H) := (g.val p.1,g.val p.2)

omit [DecidableEq X] in
theorem uniform_pairs (hd : Double H) {p : X × X} (hp : p.1 ≠ p.2) :
    Uniform (transport H p) (Finset.univ : Finset X).offDiag := by
  refine ⟨fun g => Finset.mem_offDiag.mpr
    ⟨Finset.mem_univ _,Finset.mem_univ _,g.val.injective.ne hp⟩,?_⟩
  intro a ha b hb
  obtain ⟨k,h1,h2⟩ := hd (Finset.mem_offDiag.mp ha).2.2 (Finset.mem_offDiag.mp hb).2.2
  refine ⟨Equiv.mulLeft k,fun g => ?_⟩
  change (g.val p.1,g.val p.2) = a ↔ (k.val (g.val p.1),k.val (g.val p.2)) = b
  rw [Prod.ext_iff,Prod.ext_iff]
  simp only [← h1,← h2,k.val.injective.eq_iff]

end
end GI.Splitting
