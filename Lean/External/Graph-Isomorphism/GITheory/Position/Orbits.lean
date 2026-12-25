module

public import GITheory.Position.Joint

@[expose] public section

/-!
# Short slot tests separate every perfect orbit

The test group is allowed to vary with the set of extra positions.
It suffices to handle short tests in doubly transitive permutation groups.
-/

namespace GI.Position.WreathAction

universe u v

variable {A X : Type v} [Group A] [Fintype X]

theorem kernel_projects {G : Type*} {K : Type u} [Group G] [Finite G] [Group K] [Group.IsPerfect K]
    (base : DoubleTest.{u,v}) (q : G →* Wreath A X)
    (a : G →* K) (ha : Function.Surjective a)
    (h : ∀ J : Finset X, J.card ≤ 1 + Nat.log 2 (Nat.card X) →
      ∀ k : K, ∃ g ∈ (slots q).lock J, a g = k) :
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
  obtain ⟨J,_,hj,t,ht⟩ := slot_points q (base _) _ (hf.comp ha) hk
  obtain ⟨k,rfl⟩ := hf t
  obtain ⟨g,hg,he⟩ := h J hj k
  exact ht g hg (congrArg f he)

variable {S : Type u} [Group S] [Finite S] {Z : Type*} [DecidableEq X]

theorem orbits (base : DoubleTest.{u,v}) (f : S →* Wreath A X)
    (hf : Function.Injective f) (K : Subgroup S) [Group.IsPerfect K]
    (I : Finset X) (hk : (slots f).support K ⊆ I) (ρ : RightAction S Z) (z : Z)
    (test : ∀ J : Finset X, Disjoint I J → J.card ≤ 1 + Nat.log 2 (Nat.card X) →
      ∀ k ∈ K, ∃ l ∈ (slots f).lock (I ∪ J), ρ.act z k = ρ.act z l) :
    K ≤ ρ.stabilizer z := by
  let L := (slots f).lock I
  have hc : ∀ k ∈ K, ∀ l ∈ L, Commute k l :=
    fun _ h _ h' => commute f hf hk h h'
  let b := Joint.right K L ρ z hc
  let a := Joint.left K L ρ z hc
  let q := (f.comp L.subtype).comp b
  have ha : Function.Surjective a := Joint.onto _ _ _ _ hc (by
    simpa only [Finset.union_empty] using test ∅ (by simp) (by simp))
  have hq : q.ker = b.ker := by
    ext x
    simp only [MonoidHom.mem_ker]
    change f (b x).val = 1 ↔ b x = 1
    rw [← map_one f, hf.eq_iff]
    exact ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
  apply Joint.fixed K L ρ z hc
  change b.ker.map a = ⊤
  rw [← hq]
  apply kernel_projects base _ a ha
  intro J hj k
  obtain ⟨l,hl,he⟩ := test (J \ I) (Finset.disjoint_left.mpr fun _ hi hji => (Finset.mem_sdiff.mp hji).2 hi)
    ((Finset.card_le_card Finset.sdiff_subset).trans hj) k.val k.property
  rw [Finset.union_sdiff_self_eq_union, Slots.lock_union] at hl
  obtain ⟨g,hg,hb⟩ := Joint.witness K L ρ z hc k ⟨l,hl.1⟩ he
  refine ⟨g,?_,hg⟩
  rw [lock_iff]
  change ∀ x ∈ J, (f (b g).val).outer x = x ∧ (f (b g).val).base x = 1
  have he' : b g = (⟨l,hl.1⟩ : L)⁻¹ := hb
  rw [he']
  exact (lock_iff f).mp (((slots f).lock J).inv_mem hl.2)

end GI.Position.WreathAction
