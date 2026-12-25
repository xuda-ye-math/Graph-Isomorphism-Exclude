module

public import GITheory.Group.Height.Outer.PSL.Star.Commute

@[expose] public section

/-!
# Commuting products of rank at most one

If the sum of two nonzero rank-one operators has image in a line,
their image lines coincide or their defining functionals span the same
line. A commuting transvection product admits exactly this calculation
after lifting its projective equality.
-/

namespace GI.Height.OuterBudget.Star

open Matrix GI.LinearRoot Submodule

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]

theorem span_of_member {u v : V} (hu : u ≠ 0) (h : u ∈ span F {v}) :
    span F {u} = span F {v} := by
  obtain ⟨a,rfl⟩ := mem_span_singleton.mp h
  have ha : a ≠ 0 := (smul_ne_zero_iff.mp hu).1
  exact (span_singleton_eq_span_singleton.mpr ⟨Units.mk0 a ha,rfl⟩).symm

theorem separate {f g : Module.Dual F V} (hf : f ≠ 0) (hg : g ≠ 0)
    (h : span F {f} ≠ span F {g}) : ∃ v, f v = 0 ∧ g v ≠ 0 := by
  by_contra! he
  obtain ⟨w,hw⟩ : ∃ w, f w ≠ 0 := by
    by_contra! h0
    exact hf (LinearMap.ext h0)
  apply h
  symm
  refine span_of_member hg (mem_span_singleton.mpr ⟨(f w)⁻¹ * g w,?_⟩)
  apply LinearMap.ext
  intro v
  have hv : f (v - (f v / f w) • w) = 0 := by
    rw [map_sub,map_smul,smul_eq_mul,div_mul_cancel₀ _ hw,sub_self]
  have hx := he _ hv
  rw [map_sub,map_smul,smul_eq_mul,sub_eq_zero,div_eq_mul_inv] at hx
  rw [LinearMap.smul_apply,smul_eq_mul,hx]
  ring

theorem shared (r s : Ray F V) (w : V)
    (h : ∀ t, r.f t • r.v + s.f t • s.v ∈ span F {w}) :
    span F {r.v} = span F {s.v} ∨ span F {r.f} = span F {s.f} := by
  by_cases he : span F {r.f} = span F {s.f}
  · exact Or.inr he
  obtain ⟨a,h1,h2⟩ := separate r.f_ne s.f_ne he
  obtain ⟨b,h3,h4⟩ := separate s.f_ne r.f_ne (Ne.symm he)
  have ha := h a
  have hb := h b
  rw [h1,zero_smul,zero_add] at ha
  rw [h3,zero_smul,add_zero] at hb
  have hs := (span F {w}).smul_mem (s.f a)⁻¹ ha
  have hr := (span F {w}).smul_mem (r.f b)⁻¹ hb
  rw [inv_smul_smul₀ h2] at hs
  rw [inv_smul_smul₀ h4] at hr
  exact Or.inl ((span_of_member r.v_ne hr).trans (span_of_member s.v_ne hs).symm)

namespace Ray

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
    {r s : Ray F (ι → F)} {x y : ProjectiveSpecialLinearGroup ι F}

theorem Rep.pencil [Finite F] (hr : r.Rep x) (hs : s.Rep y) (hc : Commute x y)
    (hp : x*y = 1 ∨ ∃ q : Ray F (ι → F), q.Rep (x*y)) :
    span F {r.v} = span F {s.v} ∨ span F {r.f} = span F {s.f} := by
  let := Fintype.ofFinite F
  obtain ⟨e,_⟩ := (hr.commute hs).mp hc
  obtain ⟨a,rfl,ha⟩ := hr
  obtain ⟨b,rfl,hb⟩ := hs
  have hpow : (a*b) ^ Fintype.card F = 1 := by
    rw [(lift_commute (run_card ha) hc).mul_pow,run_card ha,run_card hb,one_mul]
  have act (t : ι → F) : (a*b) • t = t + (r.f t • r.v + s.f t • s.v) := by
    rw [composition ha hb,e,mul_zero,zero_smul,add_zero,add_right_comm t,add_assoc]
  rw [← map_mul] at hp
  rcases hp with hp|⟨q,c,hc,ht⟩
  · have he := lift_eq hpow (one_pow _) (hp.trans (map_one _).symm)
    refine shared r s 0 fun t => ?_
    have hv := act t
    rw [he,one_smul,left_eq_add] at hv
    rw [hv]
    exact zero_mem _
  have he := lift_eq hpow (run_card ht) hc.symm
  refine shared r s q.v fun t => ?_
  have hv := act t
  rw [he,ht,add_right_inj] at hv
  exact mem_span_singleton.mpr ⟨_,hv⟩

end Ray
end GI.Height.OuterBudget.Star
