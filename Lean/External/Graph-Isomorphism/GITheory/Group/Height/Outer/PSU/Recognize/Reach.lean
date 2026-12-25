module

public import GITheory.Group.Height.Outer.PSU.Recognize.Stabilizer
public import GITheory.Group.Height.Outer.PSU.Levi.Kernel

@[expose] public section

/-!
# Moving the final axis to any isotropic line

Translations and one fixed Weyl element suffice. A line outside the
affine chart first receives a translation making its last component
nonzero. The Weyl element then brings it into the chart.
-/

namespace GI.Height.OuterBudget.Unitary

variable {F ι : Type*} [Field F] [StarRing F] [Fintype ι]

namespace Recognize

variable {δ z : F} {L : Subgroup (SU ι F)} {v : V ι F}

theorem in_chart (hd : δ ≠ 0) (hs : star δ = -δ)
    (ht : H ι F ≤ L) (hw : weyl ι δ hd hs ∈ L)
    (hv : form v v = 0) (ha : v.1 ≠ 0) :
    ∃ g ∈ L, ∃ c : F, c ≠ 0 ∧ v = c • g.val (0,0,1) := by
  obtain ⟨x,t,h,he⟩ := Levi.chart hv ha
  have hu : shift x t h ∈ H ι F := (mem_H _).mpr ⟨x,t,h,rfl⟩
  refine ⟨_,L.mul_mem (ht hu) hw,v.1*δ,mul_ne_zero ha hd,?_⟩
  have hx : (weyl ι δ hd hs).val (0,0,1) = δ⁻¹ • (1,0,0) := by
    rw [weyl_apply]
    simp
  rw [mul_apply,hx,map_smul,shift_at_one,smul_smul,mul_inv_cancel_right₀ hd]
  exact he

theorem step_in (hz : star z ≠ z) (hd : δ ≠ 0) (hs : star δ = -δ)
    (ht : H ι F ≤ L) (hw : weyl ι δ hd hs ∈ L)
    (hv : v ≠ 0) (ha : v.1 = 0) :
    ∃ k ∈ L, (k.val v).1 ≠ 0 := by
  have hx : ∃ x : ι → F, v.2.2 - B x v.2.1 ≠ 0 := by
    by_contra! hn
    have hz' : v.2.2 = 0 := by simpa using hn 0
    have hm := B_separates (y := v.2.1) (fun x => (sub_eq_zero.mp (hn x)).symm.trans hz')
    exact hv (Prod.ext ha (Prod.ext hm hz'))
  obtain ⟨x,hx⟩ := hx
  obtain ⟨t,h⟩ := exists_admissible hz x
  have hu : shift x t h ∈ H ι F := (mem_H _).mpr ⟨x,t,h,rfl⟩
  refine ⟨_,L.mul_mem hw (ht hu),?_⟩
  rw [mul_apply,weyl_apply,shift_apply]
  simpa only [ha,mul_zero,add_zero] using mul_ne_zero (inv_ne_zero hd) hx

theorem reachable (hz : star z ≠ z) (hd : δ ≠ 0) (hs : star δ = -δ)
    (ht : H ι F ≤ L) (hw : weyl ι δ hd hs ∈ L)
    (hv : form v v = 0) (hn : v ≠ 0) :
    ∃ g ∈ L, ∃ c : F, c ≠ 0 ∧ v = c • g.val (0,0,1) := by
  by_cases ha : v.1 = 0
  · obtain ⟨k,hk,he⟩ := step_in hz hd hs ht hw hn ha
    obtain ⟨g,hg,c,hc,he'⟩ := in_chart hd hs ht hw ((preserve k v v).trans hv) he
    refine ⟨_,L.mul_mem (L.inv_mem hk) hg,c,hc,?_⟩
    apply k.val.injective
    rw [map_smul,mul_apply,Levi.apply_inv,he']
  exact in_chart hd hs ht hw hv ha

end Recognize
end GI.Height.OuterBudget.Unitary
