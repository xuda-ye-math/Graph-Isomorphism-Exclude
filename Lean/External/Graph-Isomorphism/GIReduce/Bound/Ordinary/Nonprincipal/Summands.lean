module

public import GIReduce.Bound.Ordinary.Nonprincipal.Conjugation

@[expose] public section

/-!
# Orbit sums and their dimension charge

The new pieces are precisely the sums of the old pieces in each orbit.
Quotienting by the joint fixed space gives the same vector space as
this direct summand. Consequently the dimension charges add exactly.
-/

namespace GI.Vector.Affine.Job.Seed

open GI.FiniteAlgebra Subgroup

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {N : Frame.{0,0} p P d} {x : Job N} (w : x.Seed)
    (s : List N.G) [(listGroup s).Normal] (O : w.Orbit s)

theorem orbit_window (v : N.V) :
    v ∈ (w.orbitSystem s).window O ↔
      ∀ i, w.orbitOf s i = O → v ∈ w.system.window i := by
  change w.orbitLift s O ≤ N.action.vectors.stabilizer v ↔ _
  rw [orbitLift,iSup_le_iff]
  simp only [iSup_le_iff]
  rfl

theorem in_orbit_piece (i : w.Index) (hi : w.orbitOf s i = O) :
    w.system.piece i ≤ (w.orbitSystem s).piece O := by
  intro v hv
  apply (w.orbitSystem s).mem_piece.mpr
  intro D hd
  exact (w.orbit_window s D v).mpr fun j hj => w.system.mem_piece.mp hv j
    (fun he => hd (hj.symm.trans ((congrArg _ he).trans hi)))

theorem in_orbit_window (i : w.Index) (hi : w.orbitOf s i ≠ O) :
    w.system.piece i ≤ (w.orbitSystem s).window O :=
  (w.in_orbit_piece s _ i rfl).trans ((w.orbitSystem s).separate hi)

theorem orbit_stable : StableOn N.action (w.OrbitStab s O) ((w.orbitSystem s).piece O) := by
  intro g hg v hv
  have h := (w.orbitSystem s).moved O g v hv
  rwa [(w.orbitSystem s).mem_local.mp hg] at h

theorem orbit_in_stab : listGroup s ≤ w.OrbitStab s O :=
  fun _ hg => w.orbit_fixed s O hg

def orbit_inclusion : listGroup s →* w.OrbitStab s O :=
  Subgroup.inclusion (w.orbit_in_stab s O)

variable (hs : N.action.Simple) (hn : ¬ Principal N.action x.f)

include hs hn

theorem orbit_piece :
    (w.orbitSystem s).piece O = ⨆ i, ⨆ _ : w.orbitOf s i = O, w.system.piece i := by
  let T := ⨆ i, ⨆ _ : w.orbitOf s i = O, w.system.piece i
  have hl : T ≤ (w.orbitSystem s).piece O := iSup₂_le (w.in_orbit_piece s O)
  have ht : ⊤ ≤ T ⊔ (w.orbitSystem s).window O := by
    rw [← w.system.spans hs x.cocycle (noFixed hs w.active) hn]
    refine iSup_le fun i => ?_
    by_cases he : w.orbitOf s i = O
    · exact (le_iSup₂_of_le i he le_rfl : w.system.piece i ≤ T).trans le_sup_left
    · exact (w.in_orbit_window s O i he).trans le_sup_right
  apply le_antisymm _ hl
  intro v hv
  obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp (ht (show v ∈ ⊤ from Submodule.mem_top))
  have he := (w.orbitSystem s).joint (noFixed hs w.active)
    (((w.orbitSystem s).piece O).add_mem_iff_right (hl ha) |>.mp hv) hb
  rwa [he,add_zero]

theorem orbit_complement :
    IsCompl ((w.orbitSystem s).window O) ((w.orbitSystem s).piece O) := by
  refine ⟨Submodule.disjoint_def.mpr (fun _ hv hw =>
    (w.orbitSystem s).joint (noFixed hs w.active) hw hv),codisjoint_iff.mpr ?_⟩
  rw [sup_comm,(w.orbitSystem s).window_sup hs x.cocycle (noFixed hs w.active) hn]

noncomputable def orbitEquiv (hs : N.action.Simple) (hn : ¬ Principal N.action x.f) :
    (w.orbitSystem s).Component O ≃ₗ[ZMod p] (w.orbitSystem s).piece O :=
  Submodule.quotientEquivOfIsCompl _ _ (w.orbit_complement s O hs hn)

theorem orbit_dimension :
    Module.finrank (ZMod p) ((w.orbitSystem s).Component O) =
      Module.finrank (ZMod p) ((w.orbitSystem s).piece O) :=
  (w.orbitEquiv s O hs hn).finrank_eq

theorem orbit_dimensions :
    ∑ D : w.Orbit s, Module.finrank (ZMod p) ((w.orbitSystem s).Component D) = N.dimension := by
  have h := (w.orbitSystem s).internal hs x.cocycle (noFixed hs w.active) hn
  let e := LinearEquiv.ofBijective (DirectSum.coeLinearMap (w.orbitSystem s).piece) h
  simp_rw [fun D => w.orbit_dimension s D hs hn]
  rw [N.dimension_eq,← e.finrank_eq,Module.finrank_directSum]

theorem orbit_charge (b : ℕ) :
    ∑ D : w.Orbit s, Module.finrank (ZMod p) ((w.orbitSystem s).Component D) * b =
      N.dimension * b := by
  rw [← Finset.sum_mul,w.orbit_dimensions s hs hn]

end GI.Vector.Affine.Job.Seed
