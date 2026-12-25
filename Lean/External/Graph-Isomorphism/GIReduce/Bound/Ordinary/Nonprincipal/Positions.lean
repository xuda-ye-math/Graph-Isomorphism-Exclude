module

public import GIReduce.Bound.Ordinary.Nonprincipal.Gamma
public import GIReduce.Bound.Ordinary.Nonprincipal.Realize.Inner

@[expose] public section

/-!
# Positions, independent inner actions and the affine coordinate group

Identifying the positions in every orbit with those of a single base
orbit loses no factor. The lower bound on the order transfers from the
wreath action to the actual affine image by equality of kernels.
-/

namespace GI.Vector.Affine.Job.Seed

open GI.FiniteAlgebra Subgroup

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {N : Frame.{0,0} p P d} {x : Job N} (w : x.Seed)
    (s : List N.G) [(listGroup s).Normal] (O : w.Orbit s)

def flattenPosition (a : w.Orbit s × w.OrbitPosition s O) : w.Index :=
  w.labels.act a.2.val (w.orbitSend s O a.1)

theorem flattenPosition_orbit (a : w.Orbit s × w.OrbitPosition s O) :
    w.orbitOf s (w.flattenPosition s O a) = a.1 := by
  rw [flattenPosition,w.orbit_move,a.2.property,w.orbitSend_spec]

theorem flattenPosition_bijective : Function.Bijective (w.flattenPosition s O) := by
  constructor
  · rintro ⟨D,i⟩ ⟨E,j⟩ he
    have hd : D = E := (w.flattenPosition_orbit s O (D,i)).symm.trans
      ((congrArg (w.orbitOf s) he).trans (w.flattenPosition_orbit s O (E,j)))
    subst E
    exact Prod.ext rfl (Subtype.ext ((w.labels.actEquiv (w.orbitSend s O D)).injective he))
  · intro i
    let g := w.orbitSend s O (w.orbitOf s i)
    have he : w.orbitOf s (w.labels.act i g⁻¹) = O := by
      rw [w.orbit_move]
      exact ((w.orbitLayer s).action.act_eq_iff _ _ g).mp (w.orbitSend_spec s O _)
    exact ⟨(w.orbitOf s i,⟨_,he⟩),w.labels.inv_act i g⟩

theorem orbit_position_count :
    (w.orbitLayer s).count * w.positionCount s O = w.points.length := by
  have he := Nat.card_congr (Equiv.ofBijective _ (w.flattenPosition_bijective s O))
  rw [Nat.card_prod,← w.positionCount_eq,Nat.card_congr w.index] at he
  exact ((congrArg (· * w.positionCount s O) (Nat.card_fin _)).symm.trans he).trans
    (Nat.card_fin _)

variable (hs : N.action.Simple) (hn : ¬ Principal N.action x.f)

include hs hn

theorem orbitGamma_aut :
    (w.orbitGamma s O).ker = (w.kernelAut s O).ker := by
  apply Subgroup.ext
  intro g
  change w.orbit_inclusion s O g ∈ (w.orbitAffine s O).toPerm.ker ↔
    w.orbit_inclusion s O g ∈ (w.orbitAut s O).ker
  rw [w.orbit_affine_kernel s O hs hn,w.orbitAut_kernel]

theorem orbitImage_aut_equiv : Nonempty (w.OrbitImage s O ≃* (w.kernelAut s O).range) :=
  GI.Abelian.Types.images_equiv _ _ (w.orbitGamma_aut s O hs hn)

theorem orbitGamma_class : GammaHat d (w.OrbitImage s O) := by
  obtain ⟨e⟩ := w.orbitImage_aut_equiv s O hs hn
  have h : (w.kernelAut s O).range ≤ (w.orbitAut s O).range := by
    rintro _ ⟨g,rfl⟩
    exact ⟨w.orbit_inclusion s O g,rfl⟩
  exact GammaHat.of_injective ((inclusion h).comp e.toMonoidHom)
    ((inclusion_injective h).comp e.injective) (w.orbitAut_class s O)

variable (hu : w.U.map N.action.left.rangeRestrict ≤ (listGroup s).map N.action.left.rangeRestrict)
include hu

theorem orbitImage_lower :
    Nat.card (w.Reference s O) ^ w.positionCount s O ≤ Nat.card (w.OrbitImage s O) := by
  obtain ⟨e⟩ := w.orbitImage_aut_equiv s O hs hn
  exact (w.kernelAut_lower s O hu).trans_eq (Nat.card_congr e.symm.toEquiv)

theorem orbitImage_positions :
    Nat.card (w.OrbitPosition s O) ≤ Nat.log 2 (Nat.card (w.OrbitImage s O)) := by
  obtain ⟨e⟩ := w.orbitImage_aut_equiv s O hs hn
  rw [Nat.card_congr e.toEquiv,← w.positionCount_eq]
  exact w.positionCount_log s O hu

theorem orbitImage_nontrivial : 1 < Nat.card (w.OrbitImage s O) :=
  lt_of_lt_of_le (one_lt_pow₀ Finite.one_lt_card (w.positionCount_pos s O).ne')
    (w.orbitImage_lower s O hs hn hu)

end GI.Vector.Affine.Job.Seed
