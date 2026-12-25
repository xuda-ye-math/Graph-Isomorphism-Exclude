module

public import GITheory.Position.Budget.Test

@[expose] public section

/-!
# A perfect orbit is separated by mixed tests

The new sets may overlap the supplied support. The proof takes inverses
inside a subgroup and therefore preserves both fixation conditions.
-/

namespace GI.Position.BudgetTest

open WreathAction

universe u v

variable {A X : Type v} [Group A] [Fintype X]

theorem kernel_projects {G : Type*} {K : Type u} [Group G] [Finite G] [Group K] [Group.IsPerfect K]
    (q : G →* Wreath A X)
    (a : G →* K) (ha : Function.Surjective a)
    (h : ∀ U J : Finset X, U.card ≤ 1 → J.card ≤ Splitting.budget (Nat.card X) →
      ∀ k : K, ∃ g ∈ dual q U J, a g = k) :
    q.ker.map a = ⊤ := by
  by_contra hn
  let M := q.ker.map a
  have hM : M.Normal := q.normal_ker.map a ha
  have hK : Finite K := Finite.of_surjective a ha
  have : Nontrivial (K ⧸ M) := QuotientGroup.nontrivial_iff.mpr hn
  obtain ⟨N,hN,hs⟩ := exists_simple_quotient (K ⧸ M)
  let f := (QuotientGroup.mk' N).comp (QuotientGroup.mk' M)
  have hf : Function.Surjective f :=
    (QuotientGroup.mk'_surjective _).comp (QuotientGroup.mk'_surjective _)
  have := perfect_image f hf
  have hk : q.ker ≤ (f.comp a).ker := by
    intro x hx
    change QuotientGroup.mk' N (QuotientGroup.mk' M (a x)) = 1
    rw [show QuotientGroup.mk' M (a x) = 1 from
      (QuotientGroup.eq_one_iff _).mpr (Subgroup.mem_map_of_mem a hx),map_one]
  obtain ⟨U,J,hu,hj,t,ht⟩ := slot_points q _ (hf.comp ha) hk
  obtain ⟨k,rfl⟩ := hf t
  obtain ⟨g,hg,he⟩ := h U J hu hj k
  exact ht g hg (congrArg f he)

variable {S : Type u} [Group S] [Finite S] {Z : Type*}

theorem orbits (f : S →* Wreath A X)
    (hf : Function.Injective f) (K : Subgroup S) [Group.IsPerfect K]
    (I : Finset X) (hk : (slots f).support K ⊆ I) (ρ : RightAction S Z) (z : Z)
    (hit : ∀ U J : Finset X, U.card ≤ 1 → J.card ≤ Splitting.budget (Nat.card X) →
      ∀ k ∈ K, ∃ l ∈ test f I U J, ρ.act z k = ρ.act z l) :
    K ≤ ρ.stabilizer z := by
  let L := (slots f).lock I
  have hc : ∀ k ∈ K, ∀ l ∈ L, Commute k l :=
    fun _ h _ h' => commute f hf hk h h'
  let b := Joint.right K L ρ z hc
  let a := Joint.left K L ρ z hc
  let q := (f.comp L.subtype).comp b
  have ha : Function.Surjective a := Joint.onto _ _ _ _ hc (by
    simpa only [test_empty] using hit ∅ ∅ (by simp) (by simp))
  have hq : q.ker = b.ker := by
    ext x
    simp only [MonoidHom.mem_ker]
    change f (b x).val = 1 ↔ b x = 1
    rw [← map_one f, hf.eq_iff]
    exact ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
  apply Joint.fixed K L ρ z hc
  change b.ker.map a = ⊤
  rw [← hq]
  apply kernel_projects _ a ha
  intro U J hu hj k
  obtain ⟨l,hl,he⟩ := hit U J hu hj k.val k.property
  obtain ⟨g,hg,hb⟩ := Joint.witness K L ρ z hc k ⟨l,hl.1⟩ he
  refine ⟨g,?_,hg⟩
  rw [mem_dual]
  change (∀ x ∈ U, (f (b g).val).outer x = x ∧ (f (b g).val).base x = 1) ∧
    ∀ x ∈ J, (f (b g).val).outer x = x
  have he' : b g = (⟨l,hl.1⟩ : L)⁻¹ := hb
  rw [he']
  exact (mem_dual f).mp ((dual f U J).inv_mem hl.2)

end GI.Position.BudgetTest
