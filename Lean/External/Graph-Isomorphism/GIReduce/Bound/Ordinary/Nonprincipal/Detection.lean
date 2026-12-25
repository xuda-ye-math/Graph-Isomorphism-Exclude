module

public import GIReduce.Bound.Ordinary.Nonprincipal.Summands
public import GITheory.Abelian.Types.Kernels

@[expose] public section

/-!
# Every nonzero invariant subspace sees all factors in its orbit

A factor fixing the subspace pointwise would have all its translates
fix it as well. For the kernel inside the perfect section, minimality
then forces commutation with every factor in this orbit. Elements of
the orbit product commute with the other factors already. The section
has trivial center, so no nonidentity element of this product can be
in the kernel.
-/

namespace GI.Vector.Affine.Job.Seed

open GI.FiniteAlgebra Subgroup

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {N : Frame.{0,0} p P d} {x : Job N} (w : x.Seed)
    (s : List N.G) [(listGroup s).Normal] (O : w.Orbit s)

open GI.Abelian.Types

variable {X : Submodule (ZMod p) N.V} (hs : N.action.Simple)
    (hX : StableOn N.action (listGroup s) X) (hne : X ≠ ⊥)
    (hle : X ≤ (w.orbitSystem s).piece O)

include hs hX hne hle in
theorem factor_detected (i : w.Index) (hi : w.orbitOf s i = O) :
    ¬ X ≤ w.system.window i := by
  intro h
  have ht : X ≤ (w.orbitSystem s).window O := by
    intro v hv
    apply (w.orbit_window s O v).mpr
    intro j hj
    obtain ⟨g,hg,hg'⟩ := (w.orbit_eq s i j).mp (hi.trans hj.symm)
    have hw := w.system.moves_window i g (h (hX _ ((listGroup s).inv_mem hg) _ hv))
    change N.action.act g (N.action.act g⁻¹ v) ∈ w.system.window (w.labels.act i g) at hw
    rwa [hg',← N.action.act_mul,inv_mul_cancel,N.action.act_one] at hw
  exact hne ((Submodule.eq_bot_iff _).mpr fun _ hv =>
    (w.orbitSystem s).joint (noFixed hs w.active) (hle hv) (ht hv))

variable (hu : StableOn N.action w.U X)

def sectionKernel : Subgroup w.S := (restrict hu).left.ker.map w.project

instance sectionKernel_normal : (w.sectionKernel hu).Normal :=
  (restrict hu).left.normal_ker.map _ w.onto

omit [DecidableEq P] in
theorem sectionKernel_mem (a : w.U) :
    w.project a ∈ w.sectionKernel hu ↔ ∀ v ∈ X, N.action.act a.val v = v := by
  constructor
  · rintro ⟨b,hb,he⟩ v hv
    have he' : w.q b.val = w.q a.val := congrArg Subtype.val he
    rw [← (w.silent.congr x.cocycle he').1]
    exact (restrict_kernel hu b).mp hb _ hv
  · intro h
    exact mem_map_of_mem w.project ((restrict_kernel hu a).mpr h)

include hs hX hne hle in
theorem sectionKernel_comm (i : w.Index) (hi : w.orbitOf s i = O) :
    w.sectionKernel hu ≤ centralizer (w.factor i : Set w.S) := by
  apply le_centralizer_iff.mp
  apply commutator_eq_bot_iff_le_centralizer.mp
  apply bot_unique
  refine (commutator_le_inf _ _).trans ((w.factor_minimal i).inf_eq_bot_or_le.resolve_right ?_).le
  intro ht
  apply w.factor_detected s O hs hX hne hle i hi
  intro v hv a ha
  let b : w.U := ⟨a,w.upper_le i ha⟩
  have hb : w.project b ∈ w.factor i := by
    obtain ⟨y,hy,he⟩ := (show w.q a ∈ w.image i from ha)
    exact (show y = w.project b from Subtype.ext he) ▸ hy
  exact (w.sectionKernel_mem hu b).mp (ht hb) _ hv

theorem image_le_orbitProduct (i : w.Index) :
    w.image i ≤ w.orbitProduct s (w.orbitOf s i) := by
  rw [w.orbitProduct_eq]
  exact le_iSup₂_of_le i rfl le_rfl

include hs hX hne hle hu in
theorem orbit_faithful (a : N.G) (ha : a ∈ w.orbitLift s O)
    (hf : ∀ v ∈ X, N.action.act a v = v) : w.q a = 1 := by
  let b : w.U := ⟨a,(w.orbitSystem s).inside O ha⟩
  have hb : w.project b ∈ w.sectionKernel hu := (w.sectionKernel_mem hu b).mpr hf
  have ht : w.project b ∈ center w.S := by
    have hl : ⊤ ≤ centralizer ({w.project b} : Set w.S) := by
      rw [← w.span]
      refine iSup_le fun i y hy => mem_centralizer_singleton_iff.mpr ?_
      by_cases hi : w.orbitOf s i = O
      · exact mem_centralizer_iff.mp ((w.sectionKernel_comm s O hs hX hne hle hu i hi) hb) _ hy
      · have h : y.val ∈ w.orbitProduct s (w.orbitOf s i) :=
          w.image_le_orbitProduct s i (mem_map_of_mem w.S.subtype hy)
        apply Subtype.ext
        exact (mem_centralizer_iff.mp (w.orbitProduct_comm s hi h) (w.q a)
          ((w.orbitProduct_mem s O a).mpr ha)).symm
    exact mem_center_iff.mpr fun y => mem_centralizer_singleton_iff.mp (hl (mem_top y))
  rw [w.chief.section_minimal.center_eq_bot w.nonabelian,mem_bot] at ht
  exact congrArg Subtype.val ht

end GI.Vector.Affine.Job.Seed
