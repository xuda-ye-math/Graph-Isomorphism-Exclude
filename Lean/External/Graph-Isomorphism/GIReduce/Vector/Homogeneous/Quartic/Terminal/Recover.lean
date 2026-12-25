module

public import GIReduce.Vector.Homogeneous.Quartic.Terminal.Request

@[expose] public section

/-!
# Exact recovery on the presenting group

The reply denotes the preimage of the intersection in the quotient,
even if the original two generator lists omitted kernel elements.
Already full inputs recover the actual intersection in the cover.
-/

namespace GI.Vector.Homogeneous.Terminal.Hint

open GI.Faithful GI.Tables GI.Faithful.Ordinary

variable {G L : Type} [Group G] [Group L] {k s d : ℕ}
    {R : Numbered k s G} {μ : G →* L}
    (H : Hint d R μ) (w : Tables.Question k G) (h : Small d w)

def truncate (z : (H.request w h).Reply) : (H.request w h).Reply :=
  z.map fun a => ⟨a.generators.take ((H.request w h).measure^8),a.rep⟩

theorem truncate_exact (z : (H.request w h).Reply) (hz : (H.request w h).Good z) :
    H.truncate w h z = z := by
  cases z with
  | none => rfl
  | some a => simp only [truncate,Option.map_some,List.take_of_length_le (hz.2 a rfl)]

def recover (z : (H.request w h).Reply) : w.Reply :=
  shrink (w.problem.group (addAuxiliary R w.extra))
    ((H.truncate w h z).map (GeneratorCoset.project (Table.backward R w)))

theorem compact (z : (H.request w h).Reply) :
    Compact (w.problem.q + w.problem.q * (s + w.extra.degree)) (H.recover w h z) :=
  shrink_compact _ _

variable (z : (H.request w h).Reply) (hz : (H.request w h).Good z)

include hz

theorem recovered :
    (GeneratorCoset.interpret (H.recover w h z)).solutions =
      (H.saturate w w.problem.left).solutions ∩ (H.saturate w w.problem.right).solutions := by
  have he : (GeneratorCoset.interpret (H.truncate w h z)).solutions =
      ((H.saturate w w.problem.left).project (Table.forward R w)).solutions ∩
      ((H.saturate w w.problem.right).project (Table.forward R w)).solutions := by
    rw [H.truncate_exact w h z hz]
    exact hz.1
  rw [GeneratorCoset.project_correct,GeneratorCoset.project_correct,
    ← Set.image_inter (Table.inverse R w).injective] at he
  exact (shrink_exact _ _).trans ((projected_solutions (Table.backward R w) _).trans
    ((congrArg (Set.image (Table.backward R w)) he).trans ((Table.inverse R w).image_image _)))

theorem recover_preimage :
    (GeneratorCoset.interpret (H.recover w h z)).solutions = (projection μ w) ⁻¹'
      ((w.problem.left.project (projection μ w)).solutions ∩
        (w.problem.right.project (projection μ w)).solutions) := by
  rw [H.recovered w h z hz,H.saturate_spec,H.saturate_spec,Set.preimage_inter]

theorem recover_good (hf : Full μ w) : w.Good s (H.recover w h z) := by
  refine ⟨?_, H.compact w h z⟩
  rw [H.recovered w h z hz,H.saturate_exact w _ hf.1,H.saturate_exact w _ hf.2]

end GI.Vector.Homogeneous.Terminal.Hint
