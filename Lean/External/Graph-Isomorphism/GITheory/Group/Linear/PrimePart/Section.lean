module

public import GITheory.Group.Linear.PrimePart.Bound

@[expose] public section

/-!
# Prime-complement bounds for subquotients

A uniform bound on the abelian factors of subgroups, away from a
fixed prime, passes to the orders of solvable groups embedded in
any quotient. The argument does not require compatible Sylow choices.
-/

namespace GI.Linear.PrimePart

variable {G Q A : Type*} [Group G] [Group Q] [Group A] [Finite G] [Finite Q] [Finite A]
    {p n : ℕ}

def Capped (G : Type*) [Group G] [Finite G] (p n : ℕ) : Prop :=
  ∀ L : Subgroup G, ordCompl[p] (abelianOrder L) ≤ n ^ 13

theorem Capped.linear {K V : Type*} [Field K] [Finite K] [AddCommGroup V] [Finite V]
    [Module K V] (p : ℕ) [Fact p.Prime] [CharP K p] (H : Subgroup (V ≃ₗ[K] V)) :
    Capped H p (Nat.card V) := by
  intro L
  rw [abelianOrder.congr (L.equivMapOfInjective H.subtype H.subtype_injective)]
  exact bound p _

theorem Capped.lift (h : Capped G p n) (π : G →* Q) (hπ : Function.Surjective π) :
    Capped Q p n := by
  intro L
  have hd : abelianOrder L ∣ abelianOrder (L.comap π) := by
    rw [abelianOrder.surjection _ (π.subgroupComap_surjective L hπ)]
    exact dvd_mul_left _ _
  exact (Nat.le_of_dvd (Nat.ordCompl_pos _ (abelianOrder.pos _).ne')
    (Nat.ordCompl_dvd_ordCompl_of_dvd hd _)).trans (h _)

theorem Capped.embedded (h : Capped G p n) [Group.IsSolvable A] (f : A →* G)
    (hf : Function.Injective f) :
    ordCompl[p] (Nat.card A) ≤ n ^ 13 := by
  rw [← abelianOrder.of_solvable,abelianOrder.congr (MonoidHom.ofInjective hf)]
  exact h f.range

end GI.Linear.PrimePart
