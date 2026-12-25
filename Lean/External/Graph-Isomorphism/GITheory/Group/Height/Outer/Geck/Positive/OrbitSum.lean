module

public import GITheory.Group.Height.Outer.Geck.Positive.Folded

@[expose] public section

/-!
# Positive pairing with an entire simple orbit

Sum a positive root over its diagram orbit. The sum has a positive
simple coroot pairing. Summing across the corresponding simple orbit
and interchanging the two finite sums gives an orbit whose total
pairing with the original root is positive.
-/

namespace GI.Geck.Bruhat

open RootPairing

variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N]
  {P : RootPairing ι ℤ M N} {b : P.Base} {e : ℕ} [Finite ι]

theorem orbit_pairing_sum (D : Diagram b) (i j : ι) {k : ι} (hk : k ∈ orbit D j) :
    ∑ u ∈ orbit D i, P.pairing u j = ∑ u ∈ orbit D i, P.pairing u k := by
  obtain ⟨n, rfl⟩ := (mem_orbit_iff D j k).mp hk
  refine Finset.sum_bij (fun u _ => (D.root ^ n) u)
    (fun u hu => (orbit_mem_pow D i u n).mpr hu)
    (fun _ _ _ _ he => (D.root ^ n).injective he) ?_ ?_
  · intro v hv
    obtain ⟨u, rfl⟩ := (D.root ^ n).surjective v
    exact ⟨u, (orbit_mem_pow D i u n).mp hv, rfl⟩
  · intro u _
    rw [← diagramPower_root, Diagram.pairing]

variable [P.IsReduced]

theorem orbit_height (D : Diagram b) {i j : ι} (hj : j ∈ orbit D i) :
    b.height j = b.height i := by
  obtain ⟨n, rfl⟩ := (mem_orbit_iff D i j).mp hj
  rw [← diagramPower_root, diagram_height]

theorem orbit_sum_pos (h : TwistedType b e) (D : Diagram b) {j : ι} (hj : b.IsPos j) :
    ∃ i : b.support, 0 < ∑ u ∈ orbit D j, P.pairing u i := by
  classical
  let μ := ∑ u ∈ orbit D j, P.root u
  have hμ : μ ∈ rootCone b := by
    refine AddSubmonoid.sum_mem _ fun u hu => (root_mem_iff b u).mpr ?_
    rw [Base.IsPos, orbit_height D hu]
    exact hj
  have ht : P.coroot' j μ = 2 := by
    simp only [μ, map_sum, P.root_coroot'_eq_pairing]
    rw [Finset.sum_eq_single_of_mem j (mem_orbit D j), P.pairing_same]
    exact fun u hu hne => (orb D j).pairing_zero h hu (mem_orbit D j) hne
  have hn : μ ≠ 0 := by
    intro he
    rw [he, map_zero] at ht
    omega
  obtain ⟨i, hi⟩ := weight_nonzero hn hμ
  exact ⟨i, by simpa only [μ, map_sum, P.root_coroot'_eq_pairing] using hi⟩

theorem positive_orbit (h : TwistedType b e) (D : Diagram b) {j : ι} (hj : b.IsPos j) :
    ∃ i : b.support, 0 < ∑ v ∈ orbit D i, P.pairing j v := by
  obtain ⟨i, hi⟩ := orbit_sum_pos h D hj
  have hd : 0 < ∑ v ∈ orbit D i, ∑ u ∈ orbit D j, P.pairing u v := by
    refine Finset.sum_pos (fun v hv => ?_) ⟨i, mem_orbit D i⟩
    rw [← orbit_pairing_sum D j i hv]
    exact hi
  rw [Finset.sum_comm] at hd
  refine ⟨i, ?_⟩
  by_contra! hn
  apply hd.not_ge
  refine Finset.sum_nonpos fun u hu => ?_
  have he (x) : ∑ v ∈ orbit D i, P.pairing x v = ∑ v ∈ orbit D i, P.pairing v x :=
    Finset.sum_congr rfl fun v _ => laced_symmetric h.vertex.1 x v
  rw [he, ← orbit_pairing_sum D i j hu, ← he]
  exact hn

end GI.Geck.Bruhat
