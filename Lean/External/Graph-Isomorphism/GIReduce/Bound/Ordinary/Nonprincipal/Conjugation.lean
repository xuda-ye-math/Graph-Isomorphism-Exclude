module

public import GIReduce.Bound.Ordinary.Nonprincipal.System

@[expose] public section

/-!
# Conjugation on an orbit product and the induced affine action

The projection of a lifted orbit product has the original product as
its full preimage. Thus its normalizer contains the image of the orbit
stabilizer. The local centralizer theorem kills the kernel of this
conjugation action even on the offsets of the affine component.
-/

namespace GI.Vector.Affine.Job.Seed

open GI.FiniteAlgebra Subgroup

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {N : Frame.{0,0} p P d} {x : Job N} (w : x.Seed)
    (s : List N.G) [(listGroup s).Normal] (O : w.Orbit s)

theorem orbit_preimage : (w.orbitProduct s O).comap w.q = w.orbitLift s O := by
  have hb := (w.lower_le (w.orbitRep s O)).trans (w.in_orbitLift s (w.orbitRep_spec s O))
  rw [orbitProduct,comap_map_eq,show w.q.ker = w.B from QuotientGroup.ker_mk' _,
    sup_eq_left.mpr hb]

theorem orbitProduct_mem (a : N.G) :
    w.q a ∈ w.orbitProduct s O ↔ a ∈ w.orbitLift s O := by
  rw [← mem_comap,w.orbit_preimage]

abbrev OrbitStab := (w.orbitSystem s).localGroup O

theorem orbit_normalizes (g : w.OrbitStab s O) :
    w.q g.val ∈ normalizer (w.orbitProduct s O : Set _) := by
  apply mem_normalizer_iff.mpr
  intro y
  obtain ⟨a,rfl⟩ := QuotientGroup.mk'_surjective w.B y
  have ht := w.orbitLift_moves s O g.val⁻¹ a
  have hg : (w.orbitLayer s).action.act O g.val⁻¹ = O :=
    (w.OrbitStab s O).inv_mem g.property
  rw [hg,inv_inv] at ht
  change w.q a ∈ w.orbitProduct s O ↔ w.q g.val * w.q a * (w.q g.val)⁻¹ ∈ w.orbitProduct s O
  rwa [← map_inv,← map_mul,← map_mul,w.orbitProduct_mem,w.orbitProduct_mem]

def orbitNormalizer : w.OrbitStab s O →* normalizer (w.orbitProduct s O : Set (N.G ⧸ w.B)) :=
  (w.q.comp (w.OrbitStab s O).subtype).codRestrict _ (w.orbit_normalizes s O)

def orbitConjugation : w.OrbitStab s O →* MulAut (w.orbitProduct s O) :=
  (w.orbitProduct s O).normalizerMonoidHom.comp (w.orbitNormalizer s O)

theorem orbitConjugation_ker (g : w.OrbitStab s O) :
    g ∈ (w.orbitConjugation s O).ker ↔ w.q g.val ∈ centralizer (w.orbitProduct s O : Set _) := by
  change w.orbitNormalizer s O g ∈ (w.orbitProduct s O).normalizerMonoidHom.ker ↔ _
  rw [normalizerMonoidHom_ker]
  rfl

def orbitAffine : RightAction (w.OrbitStab s O) ((w.orbitSystem s).Component O) :=
  ((w.orbitSystem s).localLinear O).affine ((w.orbitSystem s).localOffset O)
    ((w.orbitSystem s).local_cocycle O x.cocycle)

theorem orbit_factors (hs : N.action.Simple) (hn : ¬ Principal N.action x.f) :
    (w.orbitConjugation s O).ker ≤ (w.orbitAffine s O).toPerm.ker := by
  apply (w.orbitSystem s).central_ker O hs x.cocycle (noFixed hs w.active) hn
    w.silent (w.orbitLift_perfect s O)
  apply w.silent.commutes x.cocycle
  rintro a ha _ ⟨g,hg,rfl⟩
  exact mem_centralizer_iff.mp ((w.orbitConjugation_ker s O g).mp hg) _
    ((w.orbitProduct_mem s O _).mpr ha)

end GI.Vector.Affine.Job.Seed
