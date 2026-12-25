module

public import GITheory.LogSquared.Positions.Projection
public import GITheory.Position.Orbits

@[expose] public section

/-!
# The local tuple condition implies detection of a perfect quotient
-/

noncomputable section
namespace GI.LogSquared.Positions
open GI.FiniteAlgebra Module


/-- The quotient must kill the kernel of the particular position tested. -/
def TupleTest (n : ℕ) (E : Type) (V : Type) [Field E] [AddCommGroup V] [Module E V] : Prop :=
  ∀ {H T : Type} [Group H] [Finite H] [Group T] [IsSimpleGroup T] [Group.IsPerfect T]
    (ρ : LinearRight E H V) (p : H →* T), Function.Surjective p →
    (∀ g, (∀ v, ρ.act g v = v) → p g = 1) →
    ∃ l : List V, l.length ≤ n ∧ ∃ t : T, ∀ g, (∀ v ∈ l, ρ.act g v = v) → p g ≠ t

namespace Named
variable {G I : Type} [Group G] (A : Named G I)
variable [Fintype I]

open GI.Position
def tupleBound (m : ℕ) : Prop := ∀ i, TupleTest m (A.E i) (A.V i)

abbrev Fourteen : Prop := A.tupleBound 14

variable {H K : Type} [Group H] [Finite H] [Group K] [Group.IsPerfect K]
    (b : H →* G) (a : H →* K)

theorem kernel_projects {m : ℕ} (hc : A.Central) (ht : A.tupleBound m)
    (ha : Function.Surjective a)
    (h : ∀ i (l : List (A.V i)), l.length ≤ m → ∀ k : K,
      ∃ g, (∀ v ∈ l, (A.action i).act (b g) v = v) ∧ a g = k) :
    b.ker.map a = ⊤ := by
  by_contra hn
  let M := b.ker.map a
  have hM : M.Normal := b.normal_ker.map a ha
  have hK : Finite K := Finite.of_surjective a ha
  have : Nontrivial (K ⧸ M) := QuotientGroup.nontrivial_iff.mpr hn
  obtain ⟨N,hN,hs⟩ := exists_simple_quotient (K ⧸ M)
  let f := (QuotientGroup.mk' N).comp (QuotientGroup.mk' M)
  have hf : Function.Surjective f :=
    (QuotientGroup.mk'_surjective _).comp (QuotientGroup.mk'_surjective _)
  have := perfect_image f hf
  have hk : b.ker ≤ (f.comp a).ker := by
    intro x hx
    change QuotientGroup.mk' N (QuotientGroup.mk' M (a x)) = 1
    rw [show QuotientGroup.mk' M (a x) = 1 from
      (QuotientGroup.eq_one_iff _).mpr (Subgroup.mem_map_of_mem a hx),map_one]
  obtain ⟨i,hi⟩ := A.one_projection b _ (hf.comp ha) hk hc
  let ρ : LinearRight (A.E i) H (A.V i) :=
    ⟨fun g => (A.action i).act (b g),fun x => by rw [map_one,LinearRight.act_one],
      fun g k x => by rw [map_mul,LinearRight.act_mul]⟩
  obtain ⟨l,hl,t,ht⟩ := ht i ρ _ (hf.comp ha) hi
  obtain ⟨k,rfl⟩ := hf t
  obtain ⟨g,hg,he⟩ := h i l hl k
  exact ht g hg (congrArg f he)

end Named

end GI.LogSquared.Positions
end

