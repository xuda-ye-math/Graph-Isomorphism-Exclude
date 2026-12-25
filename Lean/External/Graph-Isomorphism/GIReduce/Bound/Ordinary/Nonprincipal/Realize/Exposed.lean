module

public import GIReduce.Bound.Ordinary.Nonprincipal.Realize.Position
public import GIReduce.Bound.Height.Forward

@[expose] public section

/-!
# A faithful permutation domain for a lifted simple factor

Expose a permutation copy in the original cover. Evaluate the forward
map by sifting on the graph of the lifted generators together with
the denominator. It is constant on denominator classes. Extending by
one off the lifted factor permits an ordinary quotient lift.
-/

namespace GI.Vector.Affine.Job.Seed

open GI.FiniteAlgebra Subgroup GI.Service

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {N : Frame.{0,0} p P d} {x : Job N} (w : x.Seed) (i : w.Index)

def exposedFactor : Exposure (w.projection i) (Fintype.card P) :=
  (N.domain.restrict _).expose (w.liftedGenerators i) (w.liftedGenerators_eq i)
    _ (w.projection_onto i) (w.lowList i) (w.lowList_eq i)

theorem exposedPairs_bound :
    ((w.exposedFactor i).pairs (w.lowList i)).length ≤ 2 * Fintype.card P ^ 2 := by
  apply Exposure.pairs_length
  simpa only [lowList,Transport.asMembers,List.length_map,List.length_attach] using w.lower.short

def exposedMap : w.lift i →* (w.exposedFactor i).A :=
  (w.exposedFactor i).forward (w.lowList i) (N.domain.restrict _) (w.lowList_eq i)

theorem exposedMap_ker : (w.exposedMap i).ker = (w.projection i).ker :=
  (w.exposedFactor i).forward_ker _ _ _

def inLift (g : N.G) : Decidable (g ∈ w.lift i) :=
  decidable_of_iff (N.domain.member (w.factorGens i) g = true)
    ((N.domain.member_iff _ _).trans (by rw [w.factorGens_eq]))

def readExposed (g : N.G) : (w.exposedFactor i).A :=
  letI := w.inLift i g
  if h : g ∈ w.lift i then w.exposedMap i ⟨g,h⟩ else 1

theorem readExposed_eq (g : w.lift i) : w.readExposed i g.val = w.exposedMap i g :=
  dite_eq_left g.property

theorem readExposed_same (g h : N.G) (he : w.q g = w.q h) :
    w.readExposed i g = w.readExposed i h := by
  have hm : g ∈ w.lift i ↔ h ∈ w.lift i := by rw [lift,mem_comap,mem_comap,he]
  by_cases hg : g ∈ w.lift i
  · rw [w.readExposed_eq i ⟨g,hg⟩,w.readExposed_eq i ⟨h,hm.mp hg⟩,
      (w.exposedMap i).eq_iff,w.exposedMap_ker,← (w.projection i).eq_iff]
    exact Subtype.ext he
  simp only [readExposed,dite_eq_right hg,dite_eq_right (mt hm.mpr hg)]

def readImage (y : w.image i) : (w.exposedFactor i).A :=
  Quotient.lift (w.readExposed i) (fun a b h => w.readExposed_same i a b (Quotient.sound h)) y.val

theorem readImage_eq (g : w.lift i) :
    w.readImage i (w.projection i g) = w.exposedMap i g := w.readExposed_eq i g

def imageMap : w.image i →* (w.exposedFactor i).A where
  toFun := w.readImage i
  map_one' := by rw [← map_one (w.projection i),w.readImage_eq,map_one]
  map_mul' a b := by
    obtain ⟨g,rfl⟩ := w.projection_onto i a
    obtain ⟨h,rfl⟩ := w.projection_onto i b
    rw [← map_mul,w.readImage_eq,w.readImage_eq,w.readImage_eq,map_mul]

theorem imageMap_injective : Function.Injective (w.imageMap i) := by
  intro a b
  obtain ⟨g,rfl⟩ := w.projection_onto i a
  obtain ⟨h,rfl⟩ := w.projection_onto i b
  intro he
  have ht : w.readImage i (w.projection i g) = w.readImage i (w.projection i h) := he
  rwa [w.readImage_eq,w.readImage_eq,(w.exposedMap i).eq_iff,w.exposedMap_ker,
    ← (w.projection i).eq_iff] at ht

def imageDomain : Domain (w.image i) (w.exposedFactor i).X where
  ρ := RightAction.ofPerm ((w.exposedFactor i).A.subtype.comp (w.imageMap i))
  faithful := by
    rw [RightAction.toPerm_ofPerm]
    exact (w.exposedFactor i).A.subtype_injective.comp (w.imageMap_injective i)
  points := (w.exposedFactor i).points
  covers := (w.exposedFactor i).covers
  nodup := (w.exposedFactor i).nodup

end GI.Vector.Affine.Job.Seed
