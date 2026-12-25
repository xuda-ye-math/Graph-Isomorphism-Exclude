module

public import GITheory.Group.Height.Outer.PSU.Recognize.Fixed
public import GITheory.Group.Height.Outer.PSU.Recognize.Axis
public import GITheory.Group.Height.Outer.PSU.Matrix.Groups

@[expose] public section

/-!
# The common fixed space of the translations

The translations fix exactly the final axis. A p-subgroup containing
them has a nonzero fixed vector, hence fixes this axis pointwise.
-/

namespace GI.Height.OuterBudget.Unitary

variable {F ι : Type*} [Field F] [StarRing F] [Fintype ι]

namespace Recognize

theorem B_separates {y : ι → F} (h : ∀ x : ι → F, B x y = 0) : y = 0 := by
  classical
  funext i
  simpa [B,Pi.single_apply,apply_ite (star : F → F),ite_mul] using h (Pi.single i 1)

theorem first_component {g : SU ι F} (he : g.val (0,0,1) = (0,0,1)) (v : V ι F) :
    (g.val v).1 = v.1 := by
  have h := preserve g (0,0,1) v
  rw [he] at h
  simpa [form] using h

theorem fixes_root {g : SU ι F} (he : g.val (0,0,1) = (0,0,1))
    (k : SU ι F) (hk : k ∈ U ι F) : g * k = k * g := by
  obtain ⟨z,hz,rfl⟩ := (mem_U _).mp hk
  apply Subtype.ext
  apply LinearEquiv.ext
  intro v
  rw [mul_apply,mul_apply,root_action,root_action,map_add,map_smul,he,first_component he]

theorem common_axis {z : F} (hz : star z ≠ z) (v : V ι F)
    (hv : ∀ g ∈ H ι F, g.val v = v) : v = v.2.2 • ((0,0,1) : V ι F) := by
  obtain ⟨t,ht,hs⟩ := Hermitian.skew hz
  have h (x : ι → F) (c : F) (had : Admissible x c) :
      c*v.1 = B x v.2.1 := by
    have he := hv (shift x c had) ((mem_H _).mpr ⟨_,_,_,rfl⟩)
    rw [shift_apply] at he
    have hh := congrArg (fun y : V ι F => y.2.2) he
    dsimp only at hh
    exact sub_eq_zero.mp (add_left_cancel
      ((add_sub_assoc _ _ _).symm.trans (hh.trans (add_zero _).symm)))
  have h1 := h 0 t (skew_admissible hs)
  rw [zero_B] at h1
  have h0 := (mul_eq_zero.mp h1).resolve_left ht
  have hx : v.2.1 = 0 := by
    apply B_separates
    intro x
    obtain ⟨c,hc⟩ := exists_admissible hz x
    rw [← h x c hc,h0,mul_zero]
  exact Prod.ext (by simp [h0]) (Prod.ext (by simp [hx]) (by simp))

theorem sylow_axis [Finite F] {z : F} (hz : star z ≠ z) (S : Subgroup (SU ι F))
    (hS : IsPGroup (ringChar F) S) (hh : H ι F ≤ S) (g : SU ι F) (hg : g ∈ S) :
    g.val (0,0,1) = (0,0,1) := by
  obtain ⟨v,hv,hfix⟩ := fixed S hS
  have he := common_axis hz v (fun k hk => hfix k (hh hk))
  have hn : v.2.2 ≠ 0 := fun h => hv (he.trans (by rw [h,zero_smul]))
  apply smul_right_injective _ hn
  dsimp only
  rw [← map_smul,← he,hfix g hg]

end Recognize
end GI.Height.OuterBudget.Unitary
