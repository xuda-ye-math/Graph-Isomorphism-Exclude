module

public import GITheory.Group.Height.Outer.Payment
public import GITheory.Group.Height.Giant.Payment

@[expose] public section

/-!
# The general height estimate

There is one abelian center layer and one layer of abelian and simple
factors. For a large orbit of simple kernels the price is covered by
the drop to the upper quotient. Smaller orbits pay directly for the
index action and the height of the outer image for type I.
-/

namespace GI.Height

open Simple Subgroup

theorem mass.le_volume (G : Type) [Group G] [Finite G] : mass G ≤ volume G := by
  rcases subsingleton_or_nontrivial G with _|_
  · rw [mass.zero _]; exact Nat.zero_le _
  obtain ⟨N,_,_⟩ := exists_simple_quotient G
  have hnt : N ≠ ⊤ := QuotientGroup.nontrivial_iff.mp inferInstance
  have hs : Nat.card N < Nat.card G := by
    simpa using card_lt_of_lt (lt_top_iff_ne_top.mpr hnt)
  rw [mass.quotient N,volume.quotient N,mass.simple (G ⧸ N),volume.simple (G ⧸ N)]
  exact Nat.add_le_add (mass.le_volume N) (basic_log _)
termination_by Nat.card G
decreasing_by exact hs

variable (estimates : OuterBudget.EstimatesAt CFSG.Scale.floor)

include estimates

theorem coarse_paid {G T : Type} [Group G] [Finite G] [Group T] [Finite T]
    [IsSimpleGroup T] [Group.IsPerfect T] {F : Subgroup G} [F.Normal]
    (p : F →* T) (hp : Function.Surjective p) (n m k u v : ℕ)
    (hn : CFSG.Scale.floor ≤ n) (he : n = m+k) (hf : volume F ≤ k) (hu : price T ≤ u)
    (hv : v ≤ u) (ha : At (v + slack m) (G ⧸ F)) :
    Paid (u + slack n - 1) p := by
  exact coarse_paid_of_low p hp (fun _ => estimates T) n m k u v hn he hf hu hv ha

theorem coarse_bound (G : Type) [Group G] [Finite G] : At (coarse G) G := by
  by_cases hh : volume G ≤ CFSG.Scale.floor
  · apply (At.scaled_mass G).mono
    exact (Nat.mul_le_mul_left _ (mass.le_volume G)).trans
      ((slack.tiny hh).trans (Nat.le_add_left _ _))
  have hfloor := CFSG.Scale.floor_ge.trans (le_of_not_ge hh)
  obtain ⟨K,hk⟩ := Large.exists_large G
  have hn := hk.normal
  have he : volume G = volume (G ⧸ K) + volume K := (volume.quotient K).trans (add_comm _ _)
  have hs := hk.size
  have hp : 0 < volume K := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h] at hs
    omega
  have ih := coarse_bound (G ⧸ K)
  have hq := slack.quotient hfloor he hs
  have hr : peak (G ⧸ K) ≤ peak G := (le_max_right _ _).trans (peak.quotient K).ge
  have hc : coarse (G ⧸ K) + 2 ≤ coarse G := by unfold coarse; omega
  let Z := Large.central K
  let f := QuotientGroup.mk' Z
  let F := K.map f
  have hle : Z ≤ K := inf_le_left
  have hf : volume F ≤ volume K := volume.image _ (f.subgroupMap_surjective K)
  have hfa : At (coarse (G ⧸ K)) ((G ⧸ Z) ⧸ F) :=
    ih.equiv (QuotientGroup.quotientQuotientEquivQuotient Z K hle).symm
  have hw : Witness (coarse G-2) F := by
    refine ⟨hk.image,hfa.mono (by omega),?_⟩
    intro T _ _ _ _ p hsp
    have hu : price T ≤ peak G := by
      rw [← peak.simple T]
      exact (peak.image p hsp).trans ((peak.image _ (f.subgroupMap_surjective K)).trans
        ((le_max_left _ _).trans (peak.quotient K).ge))
    rw [show coarse G-2+1 = coarse G-1 by omega]
    exact coarse_paid estimates p hsp _ _ _ _ _ (le_of_not_ge hh) he hf hu hr hfa
  have := Large.central_commutative K
  have ha := (Witness.abelian Z hw.at_succ).at_succ
  exact ha.mono (by omega)
termination_by volume G
decreasing_by omega

end GI.Height

