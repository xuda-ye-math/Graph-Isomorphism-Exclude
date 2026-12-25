module

public import GIReduce.Bound.Height.Rows.Payments
public import GIReduce.Bound.Ordinary.Enlarge.Label
public import GITheory.Group.Height.Proper.Scaled

@[expose] public section

/-!
# Decrease for the first-stage children

The sufficient local conditions are two residual inclusions, a cheap
proper simple projection, and a relative row mass estimate. The
conversion to the task rank tolerates any row coefficient up to 16384.
-/

namespace GI.Faithful.Ordinary.Frame.RowSource

open GI.Height GI.Height.Proper Subgroup Function

variable {d : ℕ} {j : Internal d} {F : Frame j}
    (x : F.RowSource) (b : Bool) (r : x.Row b) (h : x.Contains b)

theorem type_eq : late (x.T b r) = b :=
  (F.axisLate_eq _).symm.trans (x.origin b r).property

theorem first_type (r : x.Row false) : TypeI (x.T false r) ∨ ¬ 5 ≤ letters (x.T false r) := by
  by_cases ht : TypeI (x.T false r)
  · exact Or.inl ht
  exact Or.inr fun h => Bool.false_ne_true ((x.type_eq false r).symm.trans (late_iff.mpr ⟨h,ht⟩))

theorem late_type (r : x.Row true) :
    9 ≤ letters (x.T true r) ∧ ¬ TypeI (x.T true r) :=
  ⟨Compute.late_large (x.type_eq true r),(late_iff.mp (x.type_eq true r)).2⟩

theorem core_mass :
    mass (x.core b r h) = Nat.card (x.Orbit b r) * mass (x.T b r) :=
  (x.homogeneous b r h).mass_power

theorem row_scaled {c : ℕ} (ho : mass (Simple.Outer (x.T b r)) ≤ c * mass (x.T b r)) :
    mass (x.P b r) ≤ (129+c) * mass (x.core b r h) :=
  (x.homogeneous b r h).mass_scaled (x.core_centralizer b r h) ho

theorem late_mass (r : x.Row true) (h : x.Contains true) :
    mass (x.P true r) ≤ Nat.card (x.Orbit true r) * (mass (x.T true r) + 257) := by
  have ht := (x.late_type r).1
  exact (x.homogeneous true r h).alt_size (x.core_centralizer true r h)
    ⟨_,le_trans (by decide : 7 ≤ 9) ht,(letters_mem (by omega : 5 ≤ letters (x.T true r))).2⟩

theorem upper_potential (hu : x.Preserves b r (height (x.Parent b r) - 1))
    (hnt : Nontrivial (x.P b r ⧸ x.core b r h)) :
    potential (x.P b r ⧸ x.core b r h) ≤ potential (x.Parent b r) - 1 := by
  apply potential.unit hnt
  · exact (height.le_iff.mpr (x.upper_at b r h hu)).trans_lt
      (Nat.sub_lt (x.parent_height b r) Nat.one_pos)
  exact (mass.image _ (QuotientGroup.mk'_surjective _)).trans (x.row_mass b r)

theorem upper_task (hu : x.Preserves b r (height (x.Parent b r) - 1))
    (hnt : Nontrivial (x.P b r ⧸ x.core b r h)) :
    potential (x.P b r ⧸ x.core b r h) + 1/2^15 ≤ F.taskPotential := by
  apply le_trans _ (F.part_potential (x.slot b r))
  have he := x.upper_potential b r h hu hnt
  change _ ≤ potential (x.Parent b r)
  linarith

variable (hu : x.Preserves b r (height (x.Parent b r) - 1))
    (ht : x.Preserves b r (height (x.Parent b r) - price (x.T b r)))
    (hs : Cheap (x.T b r)) {A : Subgroup (x.P b r)}

include hu ht hs

theorem proper_dichotomy (ha : A ⊔ x.core b r h = ⊤) (hne : A ≠ ⊤) :
    height A < height (x.Parent b r) ∨ height A ≤ height (x.Parent b r) ∧
      2 * mass A + mass (x.core b r h) ≤ 2 * mass (x.P b r) := by
  have hp := x.parent_height b r
  have hd := (x.homogeneous b r h).dichotomy ha hne hs (x.upper_at b r h hu)
    (fun a => by rw [Nat.sub_add_cancel hp]; exact x.paid b r h a ht)
  rw [Nat.sub_add_cancel hp] at hd
  exact hd.imp (fun hh => by omega) id

theorem proper_task {C : ℕ} (hC : 0 < C) (hmax : C ≤ 16384)
    (hm : mass (x.P b r) ≤ C * mass (x.core b r h))
    (ha : A ⊔ x.core b r h = ⊤) (hne : A ≠ ⊤) (hnt : Nontrivial A) :
    potential A + 1/2^15 ≤ F.taskPotential := by
  have hp := x.parent_height b r
  have he := (x.homogeneous b r h).proper_scaled ha hne hnt hs (x.upper_at b r h hu)
    (fun a => by rw [Nat.sub_add_cancel hp]; exact x.paid b r h a ht) hC hm
    (Nat.sub_add_cancel hp).le (x.row_mass b r)
  have hl : (2 : ℝ) * C ≤ 2^15 := by exact_mod_cast (by omega : 2*C ≤ 2^15)
  apply le_trans _ (F.part_potential (x.slot b r))
  exact (add_le_add le_rfl (one_div_le_one_div_of_le (by positivity) hl)).trans
    (le_sub_iff_add_le.mp he)

end GI.Faithful.Ordinary.Frame.RowSource
