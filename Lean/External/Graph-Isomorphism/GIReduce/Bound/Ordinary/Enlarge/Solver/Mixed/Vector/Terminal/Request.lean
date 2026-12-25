module

public import GIReduce.Bound.Ordinary.Enlarge.Solver.Mixed.Vector.Terminal.Hint
public import GIReduce.Bound.Ordinary.Enlarge.Solver.Mixed.Vector.Terminal.Packet

@[expose] public section

/-!
# A short table request with a retained cyclic subgroup

The transformation preserves the two projected cosets exactly.
Truncation uses the actual packet length including cyclic lifts.
The original fourteenth-power bound still applies.
-/

namespace GI.Faithful.Ordinary.Frame.Mixed.Vector

open GI.Tables GI.Bound

variable {G : Type} [Group G] {d s : ℕ} {R : Numbered d s G}

namespace Hint

variable (H : Hint R)

variable (w : Tables.Question d G)

def request : Short d where
  J := H.top
  B := w.extra
  q := w.problem.q
  positive := w.problem.positive
  short := w.problem.short
  left := w.problem.left.project (Table.forward R w)
  right := w.problem.right.project (Table.forward R w)
  left_full := Table.full R w _
  right_full := Table.full R w _

theorem top_log : (H.request w).topLog = Nat.clog 2 (Nat.card G) :=
  Table.topLog R w

theorem top_packet : (H.request w).topQuestion.measure ≤ w.measure R^13 := by
  obtain ⟨hs,_,hq,hg,hl,hr⟩ := Table.inputs R w
  apply Size.intersection_quadratic _ (w.problem.min_measure (addAuxiliary R w.extra))
    hs hq
  · simp only [TopQuestion.packet,Short.topQuestion,request,top,Table.cover,List.length_map]
    exact ((Nat.le_add_right _ _).trans hg).trans (Nat.le_self_pow (by decide) _)
  · exact Nat.zero_le _
  · simp only [TopQuestion.packet,Short.topQuestion,request,top,List.length_map]
    exact H.lifts_length.trans (Nat.pow_le_pow_left ((Nat.le_succ _).trans hs) _)
  · simp only [TopQuestion.packet,Short.topQuestion,request,Faithful.Packet.rows,
      List.length_map,GeneratorCoset.project]
    exact hl
  · simp only [TopQuestion.packet,Short.topQuestion,request,Faithful.Packet.rows,
      List.length_map,GeneratorCoset.project]
    exact hr

theorem length : (H.request w).measure ≤ w.measure R^14 := by
  rw [Short.measure,Short.encode,List.length_append,← Nat.add_assoc]
  exact Size.plus ((by decide : 2 ≤ 16).trans (w.problem.min_measure _))
    (H.top_packet w) ((Nat.le_add_left _ _).trans (Table.local_packet R w))

def truncate (z : (H.request w).Reply) : (H.request w).Reply :=
  z.map fun a => ⟨a.generators.take ((H.request w).measure^8),a.rep⟩

theorem truncate_exact (z : (H.request w).Reply) (hz : (H.request w).Good z) :
    H.truncate w z = z := by
  cases z with
  | none => rfl
  | some a => simp only [truncate,Option.map_some,List.take_of_length_le (hz.2 a rfl)]

def recover (z : (H.request w).Reply) : w.Reply :=
  shrink (w.problem.group (addAuxiliary R w.extra))
    ((H.truncate w z).map (GeneratorCoset.project (Table.backward R w)))

theorem recover_good (z : (H.request w).Reply) (hz : (H.request w).Good z) :
    w.Good s (H.recover w z) := by
  have he : (GeneratorCoset.interpret (H.truncate w z)).solutions =
      (w.problem.left.project (Table.forward R w)).solutions ∩
      (w.problem.right.project (Table.forward R w)).solutions := by
    rw [H.truncate_exact w z hz]
    exact hz.1
  rw [GeneratorCoset.project_correct,GeneratorCoset.project_correct,
    ← Set.image_inter (Table.inverse R w).injective] at he
  exact ⟨(shrink_exact _ _).trans ((projected_solutions (Table.backward R w) _).trans
    ((congrArg (Set.image (Table.backward R w)) he).trans ((Table.inverse R w).image_image _))),
    shrink_compact _ _⟩

end Hint

end GI.Faithful.Ordinary.Frame.Mixed.Vector
