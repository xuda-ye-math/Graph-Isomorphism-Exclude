module

public import GIReduce.Bound.Ordinary.Nonprincipal.Cells
public import GIReduce.Bound.Ordinary.Nonprincipal.Gamma
public import GIReduce.Abelian.Types.RowsInput
public import GITheory.Abelian.Types.RowsDirect

@[expose] public section

/-!
# The affine orbit table over the available top

The action factors through the given projection. A row keeps the
translation at the destination quotient. The associated independent
images are exactly the affine images of the top kernel, including any
image whose tests impose only a top restriction.
-/

namespace GI.Vector.Affine.Job.Seed

open GI.FiniteAlgebra Subgroup

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {N : Frame.{0,0} p P d} {x : Job N} (w : x.Seed)
    (s : List N.G) [(listGroup s).Normal]

open GI.Abelian.Types GI.Abelian.Preliminary Transport

variable {Q : Type} [Group Q] (t : Projection (listGroup s) Q)

theorem orbit_same_top (O : w.Orbit s) (g h : N.G) (he : t.π g = t.π h) :
    (w.orbitLayer s).action.act O g = (w.orbitLayer s).action.act O h := by
  have hh : g*h⁻¹ ∈ listGroup s := (t.maps_one _).mp (by rw [map_mul,map_inv,he,mul_inv_cancel])
  have hm := congrArg (fun D => (w.orbitLayer s).action.act D h) (w.orbit_fixed s O hh)
  rwa [← RightAction.act_mul,inv_mul_cancel_right] at hm

def orbitTop : RightAction Q (w.Orbit s) where
  act O q := (w.orbitLayer s).action.act O (t.lift q)
  act_one O := w.orbit_fixed s O ((t.maps_one _).mp (t.right_inv _))
  act_mul O a b := by
    rw [← RightAction.act_mul]
    exact w.orbit_same_top s t O _ _ (by rw [map_mul,t.right_inv,t.right_inv,t.right_inv])

theorem orbitTop_apply (O : w.Orbit s) (g : N.G) :
    (w.orbitTop s t).act O (t.π g) = (w.orbitLayer s).action.act O g :=
  w.orbit_same_top s t O _ _ (t.right_inv _)

theorem orbitTop_transitive : (w.orbitTop s t).Transitive :=
  fun O D => ⟨_,(w.orbitTop_apply s t O _).trans (w.orbitSend_spec s O D)⟩

theorem orbitTop_eq : (w.orbitTop s t).comap t.π = (w.orbitSystem s).labels :=
  RightAction.ext (funext fun O => funext (w.orbitTop_apply s t O))

def orbitMatrix : t.Rows (w.Orbit s) where
  action := w.orbitTop s t
  table := (w.orbitSystem s).table x.target
  compatible := by
    rw [w.orbitTop_eq]
    exact (w.orbitSystem s).compatible _ x.cocycle

theorem orbitMatrix_exact (hs : N.action.Simple) :
    Matches ((w.orbitMatrix s t).action.comap t.π) (w.orbitMatrix s t).table = x.solutions := by
  rw [orbitMatrix,w.orbitTop_eq]
  exact (w.orbitSystem s).table_matches x.target (noFixed hs w.active)

theorem orbit_pullback (hs : N.action.Simple) :
    (w.orbitMatrix s t).together ⁻¹' (w.orbitMatrix s t).solutions = x.solutions :=
  (w.orbitMatrix s t).preimage.trans (w.orbitMatrix_exact s t hs)

def orbitFactors (hs : N.action.Simple) (hn : ¬ Principal N.action x.f) :
    (w.orbitMatrix s t).Factors (fun O => w.OrbitImage s O) where
  project O := (w.orbitGamma s O).rangeRestrict
  onto O := (w.orbitGamma s O).rangeRestrict_surjective
  silent O h g hh := by
    rw [MonoidHom.ker_rangeRestrict] at hh
    change h.val * g ∈ (w.orbitSystem s).table x.target O ((w.orbitTop s t).act O (t.π g)) ↔
      g ∈ (w.orbitSystem s).table x.target O ((w.orbitTop s t).act O (t.π g))
    rw [w.orbitTop_apply]
    exact w.orbit_silent s O h g hh
  move O g h := by
    change h ∈ (w.orbitGamma s O).rangeRestrict.ker ↔
      MulAut.conjNormal g⁻¹ h ∈ (w.orbitGamma s ((w.orbitTop s t).act O (t.π g))).rangeRestrict.ker
    rw [w.orbitTop_apply,MonoidHom.ker_rangeRestrict,MonoidHom.ker_rangeRestrict]
    exact w.orbitGamma_move s O hs hn g h

abbrev OrbitCells := ∀ O D : w.Orbit s, w.OrbitCell s O D

variable (M : w.OrbitCells s)

def orbitEntries (O D : w.Orbit s) := (M O D).answer

theorem orbitEntries_exact : (w.orbitMatrix s t).Exact (w.orbitEntries s M) :=
  fun O D => (M O D).exact

def orbitTableInput :=
  (w.orbitMatrix s t).input (w.orbitEntries s M) (Equiv.refl _) (w.orbitEntries_exact s t M)

theorem orbitTableInput_eq :
    (w.orbitTableInput s t M).solutions =
      Matches (w.orbitTop s t) (w.orbitMatrix s t).projected :=
  (w.orbitMatrix s t).input_eq _ _ (w.orbitEntries_exact s t M)

theorem orbitTableInput_short (O D : w.Orbit s) (u : GeneratorCoset Q)
    (hu : (w.orbitTableInput s t M).cell O D = some u) :
    u.generators.length ≤ Nat.card P * Nat.card P :=
  Projection.Rows.project_length (p := t) (w.orbitEntries s M) (Equiv.refl _) _
    (fun i j => (M i j).short) O D u hu

theorem orbitTableInput_image :
    (w.orbitMatrix s t).outer '' (w.orbitMatrix s t).solutions = (w.orbitTableInput s t M).solutions :=
  (w.orbitMatrix s t).image.trans (w.orbitTableInput_eq s t M).symm

end GI.Vector.Affine.Job.Seed
