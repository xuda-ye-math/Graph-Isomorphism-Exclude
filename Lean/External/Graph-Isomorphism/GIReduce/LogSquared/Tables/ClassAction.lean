module

public import GIReduce.LogSquared.Tables.Refinement
public import GITheory.Group.Simple.Factors

@[expose] public section

/-! # A conjugacy class as a faithful base for a simple factor -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Star.ShortBase
open GI.Tables

variable {T : Type} [Group T]

variable (x : T)

def entry (g : T) : conjugatesOf x :=
  ⟨g*x*g⁻¹,isConj_iff.mpr ⟨g,rfl⟩⟩

def action : RightAction T (conjugatesOf x) where
  act y g := ⟨g⁻¹ * y.val * g,IsConj.trans y.property (isConj_iff.mpr ⟨g⁻¹,by rw [inv_inv]⟩)⟩
  act_one y := Subtype.ext (by simp)
  act_mul y g h := Subtype.ext (by simp [mul_assoc])

variable (D : Listing T)

def points := D.elements.map (entry x)

theorem all (a : conjugatesOf x) : a ∈ points x D := by
  obtain ⟨g,hg⟩ := isConj_iff.mp a.property
  exact List.mem_map.mpr ⟨g,D.all g,Subtype.ext hg⟩

variable [IsSimpleGroup T] [Group.IsPerfect T]

theorem faithful (hx : x ≠ 1) : (action x).toPerm.ker = ⊥ := by
  apply (IsSimpleGroup.eq_bot_or_eq_top_of_normal _).resolve_right
  intro he
  have hc : x ∈ Subgroup.center T := by
    apply Subgroup.mem_center_iff.mpr
    intro g
    have hf := ((action x).ker_iff_fixed g).mp (he.symm ▸ Subgroup.mem_top g)
      (⟨x,IsConj.refl x⟩ : conjugatesOf x)
    have h : g⁻¹ * x * g = x := congrArg Subtype.val hf
    calc
      g * x = g * (g⁻¹ * x * g) := congrArg (g * ·) h.symm
      _ = x * g := by simp [← mul_assoc]
  rw [GI.Simple.center_bot,Subgroup.mem_bot] at hc
  exact hx hc

theorem terminal [DecidableEq T] (hx : x ≠ 1) :
    (fixed (action x) (points x D)).group = ⊥ := by
  apply bot_unique
  intro g hg
  rw [← faithful x hx]
  exact ((action x).ker_iff_fixed g).mpr (fun a =>
    (fixed_iff _ _ _).mp hg a (all x D a))

end GI.LogSquared.Star.ShortBase
end
