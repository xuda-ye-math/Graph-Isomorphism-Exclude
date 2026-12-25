module

public import GIReduce.Bound.Ordinary.Nonprincipal.Detection

@[expose] public section

/-!
# The three local kernels

An element fixing a nonzero invariant part of the orbit sum induces
trivial conjugation, since all its commutators with the orbit product
are invisible there. This identifies both local kernels on the entire
stabilizer, and also works on a simple submodule of the top kernel.
-/

namespace GI.Vector.Affine.Job.Seed

open GI.FiniteAlgebra Subgroup

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {N : Frame.{0,0} p P d} {x : Job N} (w : x.Seed)
    (s : List N.G) [(listGroup s).Normal] (O : w.Orbit s)

theorem orbit_affine_linear :
    (w.orbitAffine s O).toPerm.ker ≤ ((w.orbitSystem s).localLinear O).left.ker := by
  intro g hg
  have h := ((w.orbitAffine s O).ker_iff_fixed _).mp hg
  change ∀ v, ((w.orbitSystem s).localLinear O).act g v +
    (w.orbitSystem s).localOffset O g = v at h
  have he := h 0
  rw [map_zero,zero_add] at he
  exact (((w.orbitSystem s).localLinear O).left_eq_one g).mpr fun v => by
    simpa only [he,add_zero] using h v

variable (hs : N.action.Simple)

include hs in
theorem orbit_linear_fixed (g : w.OrbitStab s O)
    (hg : g ∈ ((w.orbitSystem s).localLinear O).left.ker) :
    ∀ v ∈ (w.orbitSystem s).piece O, N.action.act g.val v = v := by
  intro v hv
  have he := (((w.orbitSystem s).localLinear O).left_eq_one g).mp hg
    (((w.orbitSystem s).window O).mkQ v)
  rw [(w.orbitSystem s).local_apply] at he
  exact sub_eq_zero.mp ((w.orbitSystem s).joint (noFixed hs w.active)
    (((w.orbitSystem s).piece O).sub_mem (w.orbit_stable s O _ g.property _ hv) hv)
    ((Submodule.Quotient.eq _).mp he))

include hs in
theorem orbit_central_of_fixed {X : Submodule (ZMod p) N.V}
    (hX : StableOn N.action (listGroup s) X) (hne : X ≠ ⊥)
    (hle : X ≤ (w.orbitSystem s).piece O) (hu : StableOn N.action w.U X)
    (g : w.OrbitStab s O) (hg : ∀ v ∈ X, N.action.act g.val v = v) :
    g ∈ (w.orbitConjugation s O).ker := by
  rw [w.orbitConjugation_ker]
  apply mem_centralizer_iff.mpr
  rintro _ ⟨a,ha,rfl⟩
  have hm : g.val⁻¹*a*g.val ∈ w.orbitLift s O := by
    have h := (w.orbitLift_moves s O g.val a).mp ha
    rwa [show (w.orbitLayer s).action.act O g.val = O from g.property] at h
  have hk := (w.orbitLift s O).mul_mem hm ((w.orbitLift s O).inv_mem ha)
  have hi : ∀ v ∈ X, N.action.act g.val⁻¹ v = v := by
    intro v hv
    have h := congrArg (N.action.act g.val⁻¹) (hg v hv)
    rwa [← N.action.act_mul,mul_inv_cancel,N.action.act_one,eq_comm] at h
  have he : w.q (g.val⁻¹*a*g.val*a⁻¹) = 1 := by
    apply w.orbit_faithful s O hs hX hne hle hu _ hk
    intro v hv
    rw [N.action.act_mul,N.action.act_mul,N.action.act_mul,hi v hv,
      hg _ (hu _ ((w.orbitSystem s).inside O ha) _ hv),← N.action.act_mul,
      mul_inv_cancel,N.action.act_one]
  rw [map_mul,map_inv,mul_inv_eq_one,map_mul,map_mul,map_inv,mul_assoc,inv_mul_eq_iff_eq_mul] at he
  exact he

variable (hn : ¬ Principal N.action x.f)

include hs hn

theorem orbit_linear_conjugation :
    ((w.orbitSystem s).localLinear O).left.ker ≤ (w.orbitConjugation s O).ker := by
  intro g hg
  apply w.orbit_central_of_fixed s O hs
    ((w.orbit_stable s O).mono (w.orbit_in_stab s O))
    ((w.orbitSystem s).nonzero hs x.cocycle (noFixed hs w.active) hn O) le_rfl
  · exact (w.orbit_stable s O).mono
      ((w.orbitSystem s).in_local hs x.cocycle (noFixed hs w.active) hn O)
  · exact w.orbit_linear_fixed s O hs g hg

theorem orbit_affine_kernel :
    (w.orbitAffine s O).toPerm.ker = (w.orbitConjugation s O).ker :=
  le_antisymm ((w.orbit_affine_linear s O).trans (w.orbit_linear_conjugation s O hs hn))
    (w.orbit_factors s O hs hn)

theorem orbit_linear_kernel :
    ((w.orbitSystem s).localLinear O).left.ker = (w.orbitConjugation s O).ker :=
  le_antisymm (w.orbit_linear_conjugation s O hs hn)
    ((w.orbit_factors s O hs hn).trans (w.orbit_affine_linear s O))

theorem orbit_kernel_iff (g : w.OrbitStab s O) :
    g ∈ (w.orbitAffine s O).toPerm.ker ↔
      ∀ v ∈ (w.orbitSystem s).piece O, N.action.act g.val v = v := by
  refine ⟨fun hg => w.orbit_linear_fixed s O hs g (w.orbit_affine_linear s O hg),?_⟩
  intro hg
  apply w.orbit_factors s O hs hn
  exact w.orbit_central_of_fixed s O hs ((w.orbit_stable s O).mono (w.orbit_in_stab s O))
    ((w.orbitSystem s).nonzero hs x.cocycle (noFixed hs w.active) hn O) le_rfl
    ((w.orbit_stable s O).mono
      ((w.orbitSystem s).in_local hs x.cocycle (noFixed hs w.active) hn O)) g hg

end GI.Vector.Affine.Job.Seed
