module

public import GITheory.Group.Height.Outer.PSU.Matrix.Groups
public import GITheory.Group.Height.Outer.PSU.Matrix.Weyl

@[expose] public section

/-!
# Central quotients preserve the translation parameters

A translation fixes the last basis vector. If it commutes with the Weyl
exchange, it fixes the first as well and therefore has zero parameters.
This proves injectivity on the entire translation group.
-/

namespace GI.Height.OuterBudget.Unitary

variable {F ι T : Type*} [Field F] [StarRing F] [Fintype ι] [Group T]

theorem shift_fixes_last (x : ι → F) (z : F) (hx : Admissible x z) (d : F) :
    (shift x z hx).val (0,0,d) = (0,0,d) := by
  rw [shift_apply]
  simp

theorem weyl_last (ι : Type*) [Fintype ι] (δ : F) (hd : δ ≠ 0) (hs : star δ = -δ) :
    (weyl ι δ hd hs).val (0,0,δ) = (1,0,0) := by
  rw [weyl_apply]
  simp [hd]

theorem shift_commute_weyl {x : ι → F} {z : F} {hx : Admissible x z}
    {δ : F} {hd : δ ≠ 0} {hs : star δ = -δ}
    (he : Commute (weyl ι δ hd hs) (shift x z hx)) : shift x z hx = 1 := by
  have hv := congrArg (fun g : SU ι F => g.val (0,0,δ)) he.eq
  rw [mul_apply,mul_apply,shift_fixes_last,weyl_last,shift_at_one] at hv
  exact shift_eq_one_iff.mpr (by simpa using hv.symm)

variable {u : F} (hu : star u ≠ u)
include hu

theorem central_translation {g : SU ι F} (hg : g ∈ H ι F)
    (hc : g ∈ Subgroup.center (SU ι F)) : g = 1 := by
  obtain ⟨δ,hd,hs⟩ := Hermitian.skew hu
  obtain ⟨x,z,h,rfl⟩ := (mem_H g).mp hg
  exact shift_commute_weyl (Subgroup.mem_center_iff.mp hc (weyl ι δ hd hs))

variable (q : SU ι F →* T) (hk : q.ker ≤ Subgroup.center (SU ι F))
include hk

theorem injective_H : Set.InjOn q (H ι F) := by
  intro a ha b hb he
  have hc : a * b⁻¹ ∈ Subgroup.center (SU ι F) :=
    hk (MonoidHom.mem_ker.mpr (by rw [map_mul,map_inv,he,mul_inv_cancel]))
  exact mul_inv_eq_one.mp (central_translation hu ((H ι F).mul_mem ha ((H ι F).inv_mem hb)) hc)

theorem shift_eq_projective {x y : ι → F} {z t : F} {h : Admissible x z}
    {k : Admissible y t} (he : q (shift x z h) = q (shift y t k)) : x = y ∧ z = t :=
  shift_eq_iff.mp (injective_H hu q hk ((mem_H _).mpr ⟨x,z,h,rfl⟩)
    ((mem_H _).mpr ⟨y,t,k,rfl⟩) he)

end GI.Height.OuterBudget.Unitary
