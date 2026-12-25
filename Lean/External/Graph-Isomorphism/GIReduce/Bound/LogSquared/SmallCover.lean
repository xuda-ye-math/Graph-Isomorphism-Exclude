module

public import GIReduce.Bound.LogSquared.Project

@[expose] public section

/-!
# Replacing the order-based exhaustive exit by a short faithful call

Give each block a marker in addition to the points of its base. This
action is faithful even when the base has degree zero. The former
logarithmic test implies that the entire resulting domain fits in d.
-/

namespace GI.LogSquared.Project
open GI.Faithful

variable {d : ℕ} (t : TopQuestion d)

def points := t.q + t.q*t.J.degree

theorem affordable_points (h : t.affordable) : points t ≤ d := by
  have hx (n : ℕ) : 1 ≤ Nat.clog 2 (n+2) := Nat.clog_pos (by decide) (by omega)
  unfold points
  rw [add_comm,mul_comm t.q t.J.degree]
  exact (Nat.add_le_add (Nat.mul_le_mul_right _
    (Nat.le_mul_of_pos_right _ (hx t.J.degree))) (Nat.le_mul_of_pos_right _ (hx t.q))).trans h

theorem points_size : points t ≤ t.measure^2 := by
  have h := t.degree_le
  rw [points,add_comm,← Nat.mul_succ,sq]
  exact Nat.mul_le_mul (by omega) (by omega)

def presentation (h : points t ≤ d) : Numbered d (points t) t.Source where
  action := Wreath.numbered t.q t.J.cover.group.subtype
  injective := Wreath.numbered_injective _ _ t.J.cover.group.subtype_injective
  gens := Wreath.generators t.q t.J.cover.generators
  generated := Wreath.generators_spec _ t.J.cover.generated
  classBound := GammaHat.of_injective _
    (Wreath.numbered_injective t.q _ t.J.cover.group.subtype_injective)
    (GammaHat.perm (by simpa [points] using h))

def request (h : points t ≤ d) : Faithful.Input d :=
  (presentation t h).request t.left t.right

theorem request_size (h : points t ≤ d) :
    (request t h).measure ≤ (points t+2)^5 :=
  (presentation t h).request_length _ _

def answer (D : Direct 1) (h : points t ≤ d) : t.Reply :=
  (presentation t h).recover (D.answer (request t h))

theorem good (D : Direct 1) (h : points t ≤ d) : t.Good (answer t D h) := by
  have hg := D.good (request t h)
  refine ⟨(presentation t h).recover_exact t.left t.right _ hg,?_⟩
  intro a ha
  unfold answer Numbered.recover at ha
  have hh := Option.map_eq_some_iff.mp ha
  obtain ⟨z,hz,rfl⟩ := hh
  simp only [GeneratorCoset.project,List.length_map]
  exact (hg.2 z hz).trans ((Nat.pow_le_pow_left (points_size t) 2).trans (pow_mul t.measure 2 2).ge)

end GI.LogSquared.Project
