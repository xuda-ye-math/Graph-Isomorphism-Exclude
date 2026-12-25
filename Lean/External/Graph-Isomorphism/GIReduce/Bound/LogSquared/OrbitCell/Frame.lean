module

public import GIReduce.Bound.LogSquared.OrbitCell.Numbered
public import GIReduce.Bound.Ordinary.Nonprincipal.Realize.Frame

@[expose] public section

/-!
# Descending the affine component to the marked image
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

def through (D : w.Orbit s) : Through (w.orbitInput s O hs hn D) (localPerm s O z) where
  lift := (lifts s O z).pick
  exact_lift := lifts_maps s O z
  silent := by erw [local_kernel s O z]; exact w.orbitPerm_silent s O hs hn
  bounded := bounded s O z

def frame : Frame.{0,0} p (Fin (width s O z)) d :=
  { (through s O z hs hn O).frame with
    gens := (numbered s O z).gens
    generated := (numbered s O z).generated }

omit [DecidableEq P] in
def withGens (q : Job N) (l : List N.G) (hl : listGroup l = ⊤) (v : N.V) :
    Job { N with gens := l, generated := hl } where
  f := q.f
  target := v
  cocycle := q.cocycle

def job (D : w.Orbit s) : Job (frame s O z hs hn) :=
  withGens (through s O z hs hn O).job (numbered s O z).gens
    (numbered s O z).generated (w.orbitAim s O D)

theorem frame_simple : (frame s O z hs hn).action.Simple :=
  (through s O z hs hn O).simple
    ((w.orbitSystem s).local_simple O hs x.cocycle (noFixed hs w.active) hn)

theorem frame_action (g : w.OrbitStab s O) :
    (frame s O z hs hn).action.act (project s O z g) =
      ((w.orbitSystem s).localLinear O).act g :=
  ((through s O z hs hn O).formula g).1

theorem job_formula (D : w.Orbit s) (g : w.OrbitStab s O) :
    (job s O z hs hn D).f (project s O z g) =
      (w.orbitSystem s).localOffset O g :=
  ((through s O z hs hn O).formula g).2

theorem job_exact (D : w.Orbit s) :
    (project s O z) ⁻¹' (job s O z hs hn D).solutions = w.orbitHits s O D :=
  Set.ext fun g => by
    change (job s O z hs hn D).f (project s O z g) = _ ↔
      ((w.orbitSystem s).localLinear O).act g 0 + (w.orbitSystem s).localOffset O g = _
    rw [job_formula,map_zero,zero_add]
    rfl

end GI.LogSquared.Affine.Marker
end
