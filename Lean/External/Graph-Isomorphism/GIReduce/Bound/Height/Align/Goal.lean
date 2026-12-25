module

public import GIReduce.Bound.Height.Align.Restore
public import GIReduce.Bound.Ordinary.Enlarge.Goal

@[expose] public section

/-!
# The exact agreement tested by the row subproblem

Restore the shift on the second coordinate. Equality of the two
displayed values then tests the discrepancy against the frame kernel
and the kernel of the scheduled conjugation action.
-/

namespace GI.Faithful.Ordinary.Frame

namespace RowSource

variable {d : ℕ} {j : Internal d} {F : Frame j} (x : F.RowSource) (b : Bool)

theorem same_top (g h : x.D) : x.top g = x.top h ↔ g.val*h.val⁻¹ ∈ F.kernel := by
  rw [← mul_inv_eq_one,← map_inv,← map_mul,← MonoidHom.mem_ker]
  exact x.kernel_iff _

theorem same_points (g h : x.D) :
    (x.projection b).points g = (x.projection b).points h ↔
      g.val*h.val⁻¹ ∈ (F.marked b).ker := by
  rw [← mul_inv_eq_one,← map_inv,← map_mul,MonoidHom.mem_ker,F.marked_iff]
  exact x.points_ker b _

end RowSource

namespace Stage

variable {d : ℕ} {j : Internal d} {F : Frame j} {b : Bool} (s : F.Stage b)
    (w : GeneratorCoset (j.cover.group × j.cover.group))

abbrev G := (s.source w).D

noncomputable def twist := ((s.source w).projection b).points (s.offset w).val

noncomputable def goal := (s.left w).target (s.right w) (s.twist w)

def place (p : s.G w × s.G w) : j.cover.group × j.cover.group :=
  (p.1.val,p.2.val * (s.offset w).val.val)

def limited : Set (j.cover.group × j.cover.group) :=
  {p | p.1 ∈ listGroup (s.first w) ∧
    p.2 ∈ RightSet (listGroup (s.second w)) (s.offset w).val.val ∧
    p.1*p.2⁻¹ ∈ F.kernel ∧ p.1*p.2⁻¹ ∈ (F.marked b).ker}

theorem goal_iff (p : s.G w × s.G w) :
    p ∈ s.goal w ↔ s.place w p ∈ s.limited w := by
  let x := s.source w
  let u := (s.offset w).val
  have hu : x.top u = 1 := (s.offset w).property
  have ht : x.top p.1 = x.top p.2 ↔ p.1.val*(p.2.val*u.val)⁻¹ ∈ F.kernel := by
    have he := x.same_top p.1 (p.2*u)
    rw [map_mul,hu,mul_one] at he
    exact he
  have hm : (x.projection b).points p.1 = (x.projection b).points p.2 * s.twist w ↔
      p.1.val*(p.2.val*u.val)⁻¹ ∈ (F.marked b).ker := by
    have he := x.same_points b p.1 (p.2*u)
    rw [map_mul] at he
    exact he
  exact and_congr_right' (and_congr (mul_mem_rightSet _ _ _).symm (and_congr ht hm))

theorem place_exact : s.place w '' s.goal w = s.limited w := by
  ext p
  constructor
  · rintro ⟨a,ha,rfl⟩
    exact (s.goal_iff w _).mp ha
  intro hp
  let a : s.G w := ⟨p.1,(s.source_left w).ge (Subgroup.mem_sup_left hp.1)⟩
  let c : s.G w := ⟨p.2*(s.offset w).val.val⁻¹,
    (s.source_right w).ge (Subgroup.mem_sup_left hp.2.1)⟩
  have he : s.place w (a,c) = p := Prod.ext rfl (inv_mul_cancel_right _ _)
  exact ⟨(a,c),(s.goal_iff w _).mpr (he.symm ▸ hp),he⟩

end Stage
end GI.Faithful.Ordinary.Frame
