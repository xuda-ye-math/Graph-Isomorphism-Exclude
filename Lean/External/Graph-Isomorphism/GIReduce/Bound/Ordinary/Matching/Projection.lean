module

public import GIReduce.Bound.Ordinary.Matching.Affordable

@[expose] public section

/-!
# Selecting a top for a perfect comparison

All decisions below are made before the upper quotient is solved.
The pretest is used only to prove admissibility and exactness on
valid upper answers. Runtime order checks guard arbitrary replies.
-/

namespace GI.Faithful.Ordinary.Matching

open GI.Bound GI.Faithful.Layer GI.Simple GI.Tables GI.Faithful.Inflated

variable {d a : ℕ} {j : Internal d} (F : Frame j) {hd : 5 ≤ d} (c : Rules)
    {B U : Slice (j.single hd).J} (w : PerfectStep B U) (ord : ExceptionalOrder.{0} d a)

abbrev Pair (t : TopQuestion d) := t.Source × t.Source

structure Projection where
  size : ℕ
  action : Pair (j.single hd) →* Perm size
  bounded : GammaHat d action.range
  small : size+1 ≤ (extent a).eval (Scales.mk d).P j.measure
  order : ∀ (z : (j.single hd).Pairs), (j.single hd).Valid U z →
    ∀ x, z.answer = some x → Affordable F hd c
      (Nat.clog 2 (Nat.card ((listGroup x.generators).map action)))
  kernel : ∀ (z : (j.single hd).Pairs), (j.single hd).Valid U z →
    ∀ x, z.answer = some x → ∀ g ∈ listGroup x.generators, action g = 1 →
      representation w ord g.1 = representation w ord g.2

variable {F c w ord}

namespace Projection

variable (P : Projection F c w ord) (x : GeneratorCoset (Pair (j.single hd)))

abbrev problem := compare (j.single hd).faithful (j.single hd).faithful_injective
  P.action P.bounded (representation w ord) x

theorem width (hx : x.generators.length ≤ (j.single hd).measure^108) :
    (P.problem x).width ≤ (extent a).eval (Scales.mk d).P j.measure := by
  have h : 16 ≤ (j.single hd).measure^108 :=
    (j.single hd).min_measure.trans (Nat.le_self_pow (by decide) _)
  exact Problem.width_le _ (h.trans (packet_extent j hd)) (points_extent j hd)
    P.small (grid_bound w ord) (hx.trans (packet_extent j hd))

theorem allowed (z : (j.single hd).Pairs) (hz : (j.single hd).Valid U z)
    (hx : z.answer = some x) : Affordable F hd c (P.problem x).order := by
  rw [Problem.order_eq]
  exact P.order z hz x hx

theorem uniform (z : (j.single hd).Pairs) (hz : (j.single hd).Valid U z)
    (hx : z.answer = some x) : (P.problem x).Uniform :=
  (uniform_iff _ _ _ _ _ _).mpr (P.kernel z hz x hx)

end Projection

def slotProjection (hu : U.group ≤ F.kernel) (h : ready F hd (representation w ord) = true) :
    Projection F c w ord where
  size := F.m
  action := top F hd
  bounded := top_class F hd
  small := frame_extent F
  order _ _ x _ := affordable_of_slots F hd c (top_order F hd (representation w ord) x)
  kernel z hz x hx := (uniform_iff _ _ _ _ _ _).mp (ready_uniform F hd _ h hu z hz x hx)

end GI.Faithful.Ordinary.Matching
