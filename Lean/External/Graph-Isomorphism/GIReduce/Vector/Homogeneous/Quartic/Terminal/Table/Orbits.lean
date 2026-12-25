module

public import GIReduce.Vector.Homogeneous.Quartic.Terminal.Table.Hierarchy
public import GITheory.Table.Label.Orbit

@[expose] public section

/-!
# Complete fibers through every orbit and the final conjunction
-/

namespace GI.Vector.Homogeneous.Terminal.Row

open GI.Faithful GI.Tables GI.Tables.Fixed GI.Tables.Fixed.Quartic

variable {G L : Type} [Group G] [Group L] {d k s e b : ℕ}
    {μ : G →* L} {r : Rates} (M : Service d r e b)
    (R : Numbered k s G) (t : Tables.Input G)
    (hd : 5 ≤ d) (hk : d ≤ k) (hg : GammaHat d L) (hv : Visible μ t)

include hv in
theorem orbit_fixed (i : Fin t.rows) : μ.ker ≤ (t.orbit R i).action.toPerm.ker :=
  hv.fixed.trans (Label.Orbit.kernel_roster _ _)

include hv in
theorem orbit_rows (i : Fin t.rows) : Rows μ.ker (t.orbit R i).cell :=
  fun _ _ => (stable_iff _ _).mpr (hv.stable _ _)

def orbitCalls : Orbit.Family r R t := fun i =>
  let n := (t.orbit R i).rows
  .charge ((n ^ 2 * (t.measure R + 1)) * t.measure R ^ r.operation)
    (hierarchy M R t hd hk hg (t.hierarchy R i) (Forest.orbit_le R t i)
      (orbit_fixed R t hv i) (Tree.compress R (t.orbit R i).cell))

def program : Cmd R r t (Answer G) :=
  .charge (t.buildUnits R * t.measure R ^ r.operation)
    (Orbit.combine (by omega) (orbitCalls M R t hd hk hg hv))

theorem orbit_ordinary (i : Fin t.rows) : OnlyPairs (orbitCalls M R t hd hk hg hv i) :=
  OnlyPairs.charge (hierarchy_ordinary M R t hd hk hg _ _ _ _)

theorem orbit_safe (i : Fin t.rows) : Safe μ (orbitCalls M R t hd hk hg hv i) := by
  apply Safe.charge
  apply hierarchy_safe
  · rw [Tree.compress_exact]
    exact (t.orbit R i).compatible
  rw [Rows,Tree.compress_exact]
  exact orbit_rows R t hv i

theorem orbit_correct (f : Replies R r t) : Orbit.Correct (orbitCalls M R t hd hk hg hv) f := by
  intro i h
  let c := (t.orbit R i).cell
  let T := t.hierarchy R i
  have hc : Compatible (t.orbit R i).action (entries (Tree.compress R c)) := by
    rw [Tree.compress_exact]
    exact (t.orbit R i).compatible
  have he := hierarchy_exact M R t hd hk hg (Forest.orbit_le R t i) (orbit_fixed R t hv i)
    (Tree.compress R c) T f hc h
  rw [Tree.compress_exact] at he
  exact ⟨he,hierarchy_compact M R t hd hk hg _ _ _ T f (Tree.compress_small R c)⟩

theorem loop_ordinary (l : List (Fin t.rows)) (x : Answer G) :
    OnlyPairs (Orbit.loop (by omega) (orbitCalls M R t hd hk hg hv) l x) := by
  induction l generalizing x with
  | nil => exact OnlyPairs.done _
  | cons i l ih =>
    rw [Orbit.loop]
    exact OnlyPairs.bind (OnlyPairs.charge (OnlyPairs.bind
      (orbit_ordinary M R t hd hk hg hv i) (fun _ => OnlyPairs.meet _ _ _ _ _ _))) ih

theorem loop_safe (l : List (Fin t.rows)) (x : Answer G)
    (hx : Stable μ.ker (GeneratorCoset.interpret x).solutions) :
    Safe μ (Orbit.loop (by omega) (orbitCalls M R t hd hk hg hv) l x) := by
  induction l generalizing x with
  | nil => exact Safe.done _
  | cons i l ih =>
    have hs : Stable μ.ker (t.orbit R i).solutions :=
      (orbit_rows R t hv i).matches (orbit_fixed R t hv i)
    rw [Orbit.loop]
    refine Safe.bind (Safe.charge (Safe.bind (orbit_safe M R t hd hk hg hv i) ?_)) ?_
    · intro f h
      apply Safe.meet _ _ _ _ hx
      rw [shrink_exact,(orbit_correct M R t hd hk hg hv f i h).1]
      exact hs
    intro f h
    apply ih
    rw [show _ = _ from Orbit.step_exact _ _ f (orbit_correct M R t hd hk hg hv f) i x h]
    exact fun _ _ hy hz => ⟨hx hy.1 hz,hs hy.2 hz⟩

theorem program_safe : Safe μ (program M R t hd hk hg hv) :=
  Safe.charge (Safe.charge (loop_safe M R t hd hk hg hv _ _ (fun _ _ _ _ => Orbit.start_exact _ _)))

theorem program_ordinary : OnlyPairs (program M R t hd hk hg hv) :=
  OnlyPairs.charge (OnlyPairs.charge (loop_ordinary M R t hd hk hg hv _ _))

theorem program_correct (f : Replies R r t) (h : Valid f (program M R t hd hk hg hv)) :
    t.Good s ((program M R t hd hk hg hv).run f) :=
  Orbit.correct (by omega) _ _ (orbit_correct M R t hd hk hg hv f) h

end GI.Vector.Homogeneous.Terminal.Row
