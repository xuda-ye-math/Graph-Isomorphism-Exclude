module

public import GITheory.Group.Semisimple.Lift
public import GITheory.Group.Linear.Family.Cost

@[expose] public section

/-!
# Radical-free central quotients of linear groups

The only remaining numerical input is an inequality on each individual
nonabelian simple group. In the central cover, choose a perfect lift
for each coordinate of each minimal normal subgroup. The lifts commute,
so the uniform dimension bound applies to the full product.
-/

namespace GI

universe u

namespace Simple

def OuterBound (c : ℕ) : Prop :=
  ∀ (T : Type u) [Group T] [Finite T] [IsSimpleGroup T] [Group.IsPerfect T],
    ∀ q m : ℕ, 2 ≤ q → Nat.card T ≤ q^(m^2) → 4 * outerMax T ≤ q^(m*c)

def OuterDegree (c : ℕ) : Prop :=
  ∀ (T : Type u) [Group T] [Finite T] [IsSimpleGroup T] [Group.IsPerfect T],
    ∀ d : ℕ, EmbedsSym d T → 4 * outerMax T ≤ d^c

def SectionBound (c : ℕ) : Prop :=
  ∀ (T : Type u) [Group T] [Finite T] [IsSimpleGroup T] [Group.IsPerfect T],
    ∀ q m : ℕ, 2 ≤ q → EmbedsSym (q^m) T → Nat.card T ≤ q^(m^2) →
      4 * outerMax T ≤ q^(m*c)

theorem OuterBound.sectionBound {c : ℕ} (h : OuterBound.{u} c) : SectionBound.{u} c :=
  fun T _ _ _ _ q m hq _ => h T q m hq

theorem OuterDegree.sectionBound {c : ℕ} (h : OuterDegree.{u} c) : SectionBound.{u} c := by
  intro T _ _ _ _ q m _ hd _
  rw [pow_mul]
  exact h T _ hd

end Simple

namespace RadicalFree

open Linear

variable {C : Type*} {Q : Type u} [Group C] [Finite C] [Group Q] [Finite Q]
    {K V : Type*} [Field K] [Finite K] [AddCommGroup V] [Module K V] [Finite V]

theorem linear_section {c : ℕ} (bound : Simple.SectionBound.{u} c) (hr : RadicalFree Q)
    (p : C →* Q) (hp : Function.Surjective p) (hz : p.ker ≤ Subgroup.center C)
    (σ : C →* (V ≃ₗ[K] V)) (hi : Function.Injective σ) :
    abelianOrder Q ≤ (Nat.card V)^(2*c) := by
  let _ := Fintype.ofFinite (minima Q)
  obtain ⟨P⟩ := hr.powers
  let D := fun i : Index P => Classical.choice
    (exists_lift p hp (component P i) (component_injective P i))
  let f := fun i : Index P => σ.comp (D i).L.subtype
  let b := fun i : Index P => 4 * Simple.outerMax (P i.1).T
  have hrate : ∀ i, Family.Rate (D i).L (Nat.card K) c (b i) := by
    intro i N hn hne m hg hm
    have hk := (hn.map (D i).proj (D i).onto).eq_bot_or_eq_top.resolve_right
      (fun ht => hne ((D i).minimal N ht))
    have ho := QuotientGroup.lift_surjective_of_surjective N (D i).proj (D i).onto
      ((N.map_eq_bot_iff).mp hk)
    exact bound _ _ m Finite.one_lt_card (GammaHat.of_surjective _ ho hg).simple
      (((D i).order N hne).trans hm)
  have ha : Family.Active Finset.univ f := by
    intro i _ he
    have := (D i).onto.nontrivial
    obtain ⟨x,hx⟩ := exists_ne (1 : (D i).L)
    apply hx
    apply Subtype.ext
    apply hi
    exact (DFunLike.congr_fun he x).trans (map_one σ).symm
  have hc : Family.Commuting Finset.univ f := by
    intro i _ j _ hij x y z
    have hle := (D i).commute (D j) hz (components_commute P i j hij)
    have he := Subgroup.mem_centralizer_iff.mp (hle x.property) y.val y.property
    change σ x.val (σ y.val z) = σ y.val (σ x.val z)
    rw [← mul_apply_eq_comp,← mul_apply_eq_comp,← map_mul,← map_mul,he]
  exact (hr.order P).trans (Family.product_card hrate V Finset.univ f ha hc)

theorem linear {c : ℕ} (bound : Simple.OuterBound.{u} c) (hr : RadicalFree Q)
    (p : C →* Q) (hp : Function.Surjective p) (hz : p.ker ≤ Subgroup.center C)
    (σ : C →* (V ≃ₗ[K] V)) (hi : Function.Injective σ) :
    abelianOrder Q ≤ (Nat.card V)^(2*c) :=
  hr.linear_section bound.sectionBound p hp hz σ hi

end RadicalFree
end GI
