module

public import GIE.Layers.Choose

@[expose] public section

/-! # Lifting a complement by separate generator lists -/

noncomputable section
namespace GIE.Descent.Gap

open GI GI.FiniteAlgebra.Transport GIE.Labels GI.LogSquared
open GI.LogSquared.QuotientChief GIE.Machine
open scoped Classical

variable (q : Gap)

abbrev split := q.P ⊓ q.U ≤ q.B

theorem decomposition (x : q.R) : ∃ y ∈ q.P, y⁻¹*x ∈ q.U := by
  have h : x ∈ q.P ⊔ q.U := by simp [q.supplement]
  obtain ⟨y,u,z,v,rfl⟩ := Subgroup.mem_sup_of_normal_right.mp h
  exact ⟨y,u,by rwa [inv_mul_cancel_left]⟩

def part (x : q.R) := (q.decomposition x).choose

theorem part_mem (x : q.R) : q.part x ∈ q.P := (q.decomposition x).choose_spec.1

theorem residue (x : q.R) : (q.part x)⁻¹ * x ∈ q.U := (q.decomposition x).choose_spec.2

theorem mod_upper (x : q.R) :
    QuotientGroup.mk' q.U (q.part x) = QuotientGroup.mk' q.U x :=
  QuotientGroup.eq.mpr (q.residue x)

variable {H : Type} [Group H] (a : q.R →* H) (s : q.split) (k : q.B ≤ a.ker)

include s k in
theorem agree {x y : q.R} (u : x ∈ q.P) (v : y ∈ q.P)
    (h : QuotientGroup.mk' q.U x = QuotientGroup.mk' q.U y) :
    a x = a y := by
  have e : x⁻¹*y ∈ q.P ⊓ q.U := ⟨q.P.mul_mem (q.P.inv_mem u) v,QuotientGroup.eq.mp h⟩
  exact inv_mul_eq_one.mp (by rw [← map_inv,← map_mul]; exact k (s e))

def retract (s : q.split) (k : q.B ≤ a.ker) : q.R →* H where
  toFun x := a (q.part x)
  map_one' := by
    rw [← a.map_one]
    exact q.agree a s k (q.part_mem _) (q.P.one_mem) (q.mod_upper _)
  map_mul' x y := by
    rw [← a.map_mul]
    apply q.agree a s k (q.part_mem _) (q.P.mul_mem (q.part_mem _) (q.part_mem _))
    rw [q.mod_upper,map_mul,map_mul,q.mod_upper,q.mod_upper]

theorem retract_left {x : q.R} (h : x ∈ q.P) : q.retract a s k x = a x :=
  q.agree a s k (q.part_mem x) h (q.mod_upper x)

theorem retract_right {x : q.R} (h : x ∈ q.U) : q.retract a s k x = 1 := by
  change a (q.part x) = 1
  rw [← a.map_one]
  exact q.agree a s k (q.part_mem x) (q.P.one_mem)
    ((q.mod_upper x).trans (QuotientGroup.eq.mpr (by simpa using q.U.inv_mem h)))

abbrev proj := QuotientGroup.mk' q.B

abbrev mainFactor := ChiefStep.sectionGroup q.B q.U

theorem proj_eq {x y : q.R} : q.proj x = q.proj y ↔ x⁻¹*y ∈ q.B :=
  QuotientGroup.eq

theorem comm_split (h : q.comm) : q.split := by
  have norm : (q.J ⊓ q.U).Normal := by
    constructor
    intro x hx g
    have hU : g*x*g⁻¹ ∈ q.U := (inferInstance : q.U.Normal).conj_mem x hx.2 g
    refine ⟨?_,hU⟩
    change g*x*g⁻¹ ∈ q.J
    obtain ⟨p,u,v,w,rfl⟩ := Subgroup.mem_sup_of_normal_right.mp
      (show g ∈ q.P ⊔ q.U by rw [q.supplement]; exact Subgroup.mem_top g)
    have a : q.proj v * q.proj x = q.proj x * q.proj v := by
      have t : IsMulCommutative q.mainFactor := h
      exact congrArg Subtype.val ((isMulCommutative_iff.mp t)
        ⟨_,q.U.mem_map_of_mem q.proj w⟩ ⟨_,q.U.mem_map_of_mem q.proj hx.2⟩)
    have b : x⁻¹*(v*x*v⁻¹) ∈ q.B :=
      q.proj_eq.mp (by rw [map_mul,map_mul,map_inv,a,mul_inv_cancel_right])
    have e := q.J.mul_mem hx.1 (show x⁻¹*(v*x*v⁻¹) ∈ q.J from (show q.B ≤ q.J from le_sup_right) b)
    rw [mul_inv_cancel_left] at e
    have j : p ∈ q.J := (show q.P ≤ q.J from le_sup_left) u
    simpa only [mul_inv_rev,mul_assoc] using q.J.mul_mem (q.J.mul_mem j e) (q.J.inv_mem j)
  rcases q.chief.gap _ norm (le_inf le_sup_right q.chief.strict.le) inf_le_right with e|e
  · exact (inf_le_inf_right _ (show q.P ≤ q.J from le_sup_left)).trans e.le
  · have v : q.U ≤ q.J := inf_eq_right.mp e
    exact (q.incomplete (top_unique (q.supplement.ge.trans (sup_le le_sup_left v)))).elim

end GIE.Descent.Gap
