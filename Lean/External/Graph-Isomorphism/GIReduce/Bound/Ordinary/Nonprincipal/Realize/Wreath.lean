module

public import GIReduce.Bound.Ordinary.Nonprincipal.Realize.Position

@[expose] public section

/-!
# The local wreath coordinates and their kernel

A route takes a label to the chosen reference factor, with the same
orientation as the seed coordinates. The outer permutation and every
routed automorphism are trivial precisely on the centralizer of the
whole orbit product.
-/

namespace GI.Vector.Affine.Job.Seed

open GI.FiniteAlgebra Subgroup

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {N : Frame.{0,0} p P d} {x : Job N} (w : x.Seed)
    (s : List N.G) [(listGroup s).Normal] (O : w.Orbit s)

abbrev Reference := w.image (w.orbitRep s O)

def orbitAut : w.OrbitStab s O →* Wreath (MulAut (w.Reference s O)) (w.OrbitPosition s O) where
  toFun g := ⟨fun j => w.conjugation _ (w.route _ j.val g.val),(w.positionAction s O).toPerm g⟩
  map_one' := Wreath.ext (funext fun j => by simp [route_one]) (map_one _)
  map_mul' g h := by
    refine Wreath.ext (funext fun j => ?_) (map_mul _ _ _)
    change w.conjugation _ (w.route _ j.val (g.val*h.val)) =
      w.conjugation _ (w.route _ j.val g.val) *
        w.conjugation _ (w.route _ (((w.positionAction s O).toPerm g)⁻¹ j).val h.val)
    rw [RightAction.inv_toPerm_apply,w.position_move,w.route_mul,map_mul]

theorem orbitAut_outer (g : w.OrbitStab s O) :
    (w.orbitAut s O g).outer = 1 ↔
      ∀ j : w.OrbitPosition s O, w.labels.act j.val g.val = j.val := by
  change (w.positionAction s O).toPerm g = 1 ↔ _
  rw [← MonoidHom.mem_ker,RightAction.ker_iff_fixed]
  exact ⟨fun h j => congrArg Subtype.val (h j),fun h j => Subtype.ext (h j)⟩

theorem orbit_central (g : N.G) :
    w.q g ∈ centralizer (w.orbitProduct s O : Set _) ↔
      ∀ j : w.OrbitPosition s O, w.q g ∈ centralizer (w.image j.val : Set _) := by
  constructor
  · intro h j
    have hj : w.image j.val ≤ w.orbitProduct s O := by
      rw [w.orbitProduct_eq]
      exact le_iSup₂_of_le _ j.property le_rfl
    exact centralizer_le hj h
  intro h
  have ht : w.orbitProduct s O ≤ centralizer {w.q g} := by
    rw [w.orbitProduct_eq]
    exact iSup₂_le fun j hj t ht => mem_centralizer_singleton_iff.mpr
      (mem_centralizer_iff.mp (h ⟨j,hj⟩) _ ht)
  exact mem_centralizer_iff.mpr fun _ ha => mem_centralizer_singleton_iff.mp (ht ha)

theorem orbitAut_iff (g : w.OrbitStab s O) :
    w.orbitAut s O g = 1 ↔ w.q g.val ∈ centralizer (w.orbitProduct s O : Set _) := by
  rw [w.orbit_central]
  constructor
  · intro h j
    have hf := (w.orbitAut_outer s O g).mp (congrArg Wreath.outer h) j
    exact (w.local_ker (w.orbitRep s O) j.val g.val hf).mp (congrFun (congrArg Wreath.base h) j)
  intro h
  have hf (j : w.OrbitPosition s O) := w.fixed_if_central j.val (h j)
  refine Wreath.ext (funext fun j => ?_) ((w.orbitAut_outer s O g).mpr hf)
  exact (w.local_ker (w.orbitRep s O) j.val g.val (hf j)).mpr (h j)

theorem orbitAut_kernel : (w.orbitAut s O).ker = (w.orbitConjugation s O).ker :=
  Subgroup.ext fun g => (w.orbitAut_iff s O g).trans (w.orbitConjugation_ker s O g).symm

end GI.Vector.Affine.Job.Seed
