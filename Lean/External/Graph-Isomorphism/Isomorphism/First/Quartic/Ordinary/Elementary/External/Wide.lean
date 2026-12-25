module

public import GIReduce.Bound.Ordinary.Elementary.Screen
public import GIReduce.Bound.Ordinary.Elementary.Quotient

@[expose] public section

/-!
# Stability of the two orbit tests on the available quotient

The section of the quotient does not change either set of reachable
vectors. Hence both searches overflow on the quotient as they did on
the original cover. The top program may start at the origin test.
-/

namespace GI.Vector.Affine.Job

open GI.Faithful GI.Tables.Bounded

variable {p d m c : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0} p P d} {x : Job N}

theorem Through.wide {f : N.G →* Perm m} (t : Through x f) (h : x.WideOrbit c) :
    t.job.WideOrbit c := by
  have hs : Set.range t.job.f = Set.range x.f := by
    ext y
    constructor
    · rintro ⟨a,rfl⟩
      exact ⟨t.lift a,rfl⟩
    · rintro ⟨g,rfl⟩
      exact ⟨f.rangeRestrict g,(t.formula g).2⟩
  have ht : Set.range (t.job.motion.act t.job.target) = Set.range (x.motion.act x.target) := by
    ext y
    constructor
    · rintro ⟨a,rfl⟩
      exact ⟨t.lift a,rfl⟩
    · rintro ⟨g,rfl⟩
      refine ⟨f.rangeRestrict g,?_⟩
      change N.action.act (t.lift (f.rangeRestrict g)) x.target +
        x.f (t.lift (f.rangeRestrict g)) = N.action.act g x.target + x.f g
      rw [(t.formula g).1,(t.formula g).2]
  exact ⟨by rw [hs]; exact h.source,by rw [ht]; exact h.target⟩

theorem WideOrbit.probe_eq [DecidableEq P] (h : x.WideOrbit c) :
    x.probe c = .inr ⟨h⟩ := by
  let _ := N.coords.decEq
  unfold probe
  dsimp only
  split
  · rename_i _ he
    have hl := Orbit.listed x.motion 0 N.gens N.generated he
    rw [funext x.motion_zero] at hl
    exact (h.source.not_ge hl).elim
  · split
    · rename_i _ he
      exact (h.target.not_ge (Orbit.listed x.motion x.target N.gens N.generated he)).elim
    · rfl

end GI.Vector.Affine.Job
