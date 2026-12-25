module

public import GIReduce.Bound.LogSquared.Active.Detect

@[expose] public section

/-!
# Replacing the local action in every position of one orbit
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Affine.Marker
open GI.Vector.Affine GI.FiniteAlgebra Subgroup GI.Sift
variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {N : Frame.{0,0} p P d} {x : Job N} {w : x.Seed}
    (s : List N.G) [(listGroup s).Normal] (O : w.Orbit s)
    (z : Marker w (w.orbitRep s O))

abbrev Symbols := Equiv.Perm z.letters.Index

def packed : w.OrbitStab s O →* Wreath (Symbols s O z) (w.OrbitPosition s O) where
  toFun g := ⟨fun j => z.tests (w.route _ j.val g.val),(w.positionAction s O).toPerm g⟩
  map_one' := Wreath.ext (funext fun j => by simp [Job.Seed.route_one]) (map_one _)
  map_mul' g h := by
    refine Wreath.ext (funext fun j => ?_) (map_mul _ _ _)
    change z.tests (w.route _ j.val (g.val*h.val)) =
      z.tests (w.route _ j.val g.val) *
        z.tests (w.route _ (((w.positionAction s O).toPerm g)⁻¹ j).val h.val)
    rw [RightAction.inv_toPerm_apply,w.position_move,w.route_mul,map_mul]

theorem packed_kernel : (packed s O z).ker = (w.orbitAut s O).ker := by
  have ht (a : w.labels.stabilizer (w.orbitRep s O)) :
      z.tests a = 1 ↔ w.conjugation _ a = 1 := by
    rw [← MonoidHom.mem_ker,z.tests_kernel,MonoidHom.mem_ker]
  ext g
  constructor
  · intro h
    have ho := congrArg Wreath.outer (show packed s O z g = 1 from h)
    exact Wreath.ext (funext fun j =>
      (ht (w.route _ j.val g.val)).mp (congrFun (congrArg Wreath.base
        (show packed s O z g = 1 from h)) j))
      ho
  intro h
  have ho := congrArg Wreath.outer (show w.orbitAut s O g = 1 from h)
  exact Wreath.ext (funext fun j =>
    (ht (w.route _ j.val g.val)).mpr (congrFun (congrArg Wreath.base
      (show w.orbitAut s O g = 1 from h)) j))
    ho

end GI.LogSquared.Affine.Marker
end
