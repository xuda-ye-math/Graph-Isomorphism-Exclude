module

public import GIReduce.Bound.Ordinary.Nonprincipal.Realize.Numbered
public import GIReduce.Bound.Ordinary.Elementary.Quotient

@[expose] public section

/-!
# A faithful simple affine question over the local image

The orbit quotient first carries the stabilizer action on the original
domain. Descend through the numbered local permutation map using its
paired lifts. Reuse the same frame for all target orbits and retain
the compressed generators on that domain.
-/

namespace GI.Vector.Affine.Job.Seed

open GI.FiniteAlgebra GI.Faithful

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {N : Frame.{0,0} p P d} {x : Job N} (w : x.Seed)
    (s : List N.G) [(listGroup s).Normal] (O : w.Orbit s)

variable (hs : N.action.Simple) (hn : ¬ Principal N.action x.f)

def orbitCover : Frame.{0,0} p P d where
  G := w.OrbitStab s O
  V := (w.orbitSystem s).Component O
  finite := Finite.of_surjective _ ((w.orbitSystem s).window O).mkQ_surjective
  π := (N.domain.restrict (w.OrbitStab s O)).ρ
  faithful := (N.domain.restrict _).faithful
  points := N.points
  full := N.full
  gens := w.orbitGens s O
  generated := w.orbitGens_eq s O
  action := (w.orbitSystem s).localLinear O
  coords := w.orbitCoords s O
  bounded := N.bounded.section_of (w.orbit_section s O _
    ((w.orbitAut_kernel s O).le.trans (w.orbit_linear_kernel s O hs hn).ge))

def orbitInput (D : w.Orbit s) : Job (w.orbitCover s O hs hn) where
  f := (w.orbitSystem s).localOffset O
  target := w.orbitAim s O D
  cocycle := (w.orbitSystem s).local_cocycle O x.cocycle

theorem orbitInput_exact (D : w.Orbit s) :
    (w.orbitInput s O hs hn D).solutions = w.orbitHits s O D := by
  ext g
  change (w.orbitSystem s).localOffset O g = _ ↔
    ((w.orbitSystem s).localLinear O).act g 0 + (w.orbitSystem s).localOffset O g = _
  rw [map_zero,zero_add]
  rfl

theorem orbitPerm_silent :
    Silent (w.orbitCover s O hs hn).action (w.orbitInput s O hs hn O).f (w.orbitPerm s O).ker := by
  constructor
  · exact fun g hg => (((w.orbitSystem s).localLinear O).left_eq_one g).mp
      ((w.orbitPerm_linear s O hs hn).le hg)
  intro g hg
  have hf := ((w.orbitAffine s O).ker_iff_fixed g).mp ((w.orbitPerm_affine s O hs hn).le hg) 0
  change ((w.orbitSystem s).localLinear O).act g 0 + (w.orbitSystem s).localOffset O g = 0 at hf
  rw [map_zero,zero_add] at hf
  exact hf

def orbitThrough (D : w.Orbit s) : Through (w.orbitInput s O hs hn D) (w.orbitPerm s O) where
  lift := (w.orbitLifts s O).pick
  exact_lift := w.orbitLifts_maps s O
  silent := w.orbitPerm_silent s O hs hn
  bounded := w.orbitPermImage_class s O

def orbitFrame : Frame.{0,0} p (Fin (w.orbitWidth s O)) d :=
  { (w.orbitThrough s O hs hn O).frame with
    gens := (w.orbitNumbered s O).gens
    generated := (w.orbitNumbered s O).generated }

omit [DecidableEq P] in
def withGens (q : Job N) (l : List N.G) (hl : listGroup l = ⊤) (v : N.V) :
    Job { N with gens := l, generated := hl } where
  f := q.f
  target := v
  cocycle := q.cocycle

def orbitJob (D : w.Orbit s) : Job (w.orbitFrame s O hs hn) :=
  withGens (w.orbitThrough s O hs hn O).job (w.orbitNumbered s O).gens
    (w.orbitNumbered s O).generated (w.orbitAim s O D)

theorem orbitFrame_simple : (w.orbitFrame s O hs hn).action.Simple :=
  (w.orbitThrough s O hs hn O).simple
    ((w.orbitSystem s).local_simple O hs x.cocycle (noFixed hs w.active) hn)

theorem orbitFrame_action (g : w.OrbitStab s O) :
    (w.orbitFrame s O hs hn).action.act (w.orbitProject s O g) =
      ((w.orbitSystem s).localLinear O).act g :=
  ((w.orbitThrough s O hs hn O).formula g).1

theorem orbitJob_formula (D : w.Orbit s) (g : w.OrbitStab s O) :
    (w.orbitJob s O hs hn D).f (w.orbitProject s O g) =
      (w.orbitSystem s).localOffset O g :=
  ((w.orbitThrough s O hs hn O).formula g).2

theorem orbitJob_exact (D : w.Orbit s) :
    (w.orbitProject s O) ⁻¹' (w.orbitJob s O hs hn D).solutions = w.orbitHits s O D :=
  Set.ext fun g => by
    change (w.orbitJob s O hs hn D).f (w.orbitProject s O g) = _ ↔
      ((w.orbitSystem s).localLinear O).act g 0 + (w.orbitSystem s).localOffset O g = _
    rw [w.orbitJob_formula,map_zero,zero_add]
    rfl

end GI.Vector.Affine.Job.Seed
