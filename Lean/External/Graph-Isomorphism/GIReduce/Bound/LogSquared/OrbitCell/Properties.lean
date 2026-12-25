module

public import GIReduce.Bound.LogSquared.OrbitCell.Frame
public import GIReduce.Bound.Ordinary.Nonprincipal.Realize.Bounds

@[expose] public section

/-!
# The marked job remains nonprincipal with simple faithful action
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Affine.Marker
open GI.Vector.Affine GI.FiniteAlgebra Subgroup GI.Sift
variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {N : Frame.{0,0} p P d} {x : Job N} {w : x.Seed}
    (s : List N.G) [(listGroup s).Normal] (O : w.Orbit s)
    (z : Marker w (w.orbitRep s O))
open GI.Faithful GI.FiniteAlgebra.Transport
variable (hs : N.action.Simple) (hn : ¬ Principal N.action x.f)

open GI.Vector.Affine.Job

theorem job_nonprincipal (D : w.Orbit s) :
    ¬ Principal (frame s O z hs hn).action (job s O z hs hn D).f := by
  rintro ⟨v,hv⟩
  apply (w.orbitSystem s).local_nonprincipal O hs x.cocycle (noFixed hs w.active) hn
    w.silent (w.orbitLift_perfect s O)
  refine ⟨v,fun g _ => ?_⟩
  have ht := hv (project s O z g)
  rwa [frame_action,job_formula] at ht

theorem frame_faithful : Function.Injective (frame s O z hs hn).action.left := by
  apply (injective_iff_map_eq_one _).mpr
  intro a ha
  obtain ⟨g,rfl⟩ := project_onto s O z a
  have hf := ((frame s O z hs hn).action.left_eq_one _).mp ha
  rw [frame_action] at hf
  exact Subtype.ext (MonoidHom.mem_ker.mp (((w.orbitPerm_linear s O hs hn).ge.trans (local_kernel s O z).ge)
    ((((w.orbitSystem s).localLinear O).left_eq_one g).mpr hf)))

theorem frame_dimension :
    (frame s O z hs hn).dimension = Module.finrank (ZMod p) ((w.orbitSystem s).piece O) :=
  (frame s O z hs hn).dimension_eq.trans (w.orbit_dimension s O hs hn)

theorem frame_positive : 0 < (frame s O z hs hn).dimension := by
  rw [frame_dimension,Module.finrank_pos_iff]
  exact Submodule.nontrivial_iff_ne_bot.mpr
    ((w.orbitSystem s).nonzero hs x.cocycle (noFixed hs w.active) hn O)

theorem frame_width : (frame s O z hs hn).width = N.width := by
  change max (w.orbitCoords s O).gens.length (w.orbitCoords s O).tests.length = _
  rw [(w.orbit_lengths s O).1,(w.orbit_lengths s O).2]
  rfl

end GI.LogSquared.Affine.Marker
end
