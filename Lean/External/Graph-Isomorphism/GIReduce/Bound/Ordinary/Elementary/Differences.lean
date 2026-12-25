module

public import GIReduce.Bound.Ordinary.Elementary.Slots

@[expose] public section

/-!
# Kernel differences are generated in the individual slots

An element of an ordinary kernel is a product of its coordinate
lifts modulo the initial denominator. Conjugation by a coordinate
lift changes every vector in a single piece. Consequently the
quotient by the sum of all pieces is a trivial kernel module, even
when the elementary section has a correlated denominator.
-/

namespace GI.Faithful.Ordinary.Elementary.Slots

open GI.Faithful.Layer
open scoped IsMulCommutative GI.Faithful.Layer.Slice

variable {d : ℕ} {j : Internal d} (F : Frame j) (B U : Slice j.base)
    [v : B.VectorLayer U] (hb : j.cover.denominator ≤ B.group)
    (hu : U.group ≤ F.kernel)

def total := ⨆ i, piece F B U hb i

include hb in
theorem zero (g : j.cover.group) (hg : j.cover.project g = 1) (x : Space B U) :
    (action B U).act g x = x := by
  apply Additive.toMul.injective
  apply Subtype.ext
  have he : B.cover.project g = 1 :=
    B.cover.ker_project.ge (hb (j.cover.ker_project.le hg))
  rw [act,he,inv_one,one_mul,mul_one]

include hu in
theorem one_difference (i : Fin F.m) (g : F.kernel) (x : Space B U) :
    (action B U).act (F.lift i g).val x - x ∈ piece F B U hb i := by
  rw [mem_piece,sub_eq_add_neg]
  change ((action B U).act (F.lift i g).val x).toMul.val * x.toMul.val⁻¹ ∈ F.imagePart (Frame.lower B hb) i
  rw [act,mul_assoc,mul_assoc,← mul_assoc x.toMul.val]
  have hi : B.cover.project (F.lift i g).val ∈ F.imagePart (Frame.lower B hb) i := by
    exact ⟨F.factor i g,⟨g,rfl⟩,congrArg (Frame.lower B hb) (F.value i g).symm⟩
  apply Subgroup.mul_mem _ (Subgroup.inv_mem _ hi)
  obtain ⟨u,h,hx⟩ := x.toMul.property
  have hx' : B.cover.project u = x.toMul.val := hx
  have he := F.lower_conjugate B hb u i _ hi
  rwa [hx',show F.slots u = 1 from F.trivial (hu h),Equiv.Perm.one_apply] at he

include hu in
theorem telescope (l : List (Fin F.m)) (g : F.kernel)
    (h : ∀ i, i ∉ l → F.factor i g = 1) (x : Space B U) :
    (action B U).act g.val x - x ∈ total F B U hb := by
  induction l generalizing g x with
  | nil =>
    have hz := (F.separate g).mp (fun i => h i List.not_mem_nil)
    rw [zero B U hb _ hz,sub_self]
    exact Submodule.zero_mem _
  | cons i l ih =>
    let a := F.lift i g
    have hk (b : Fin F.m) (hn : b ∉ l) : F.factor b (a⁻¹ * g) = 1 := by
      rw [map_mul,map_inv]
      by_cases he : i = b
      · subst b
        rw [show F.factor i a = F.factor i g from F.same i g,inv_mul_cancel]
      rw [show F.factor b a = 1 from F.different i b he g,
        h b (by simp [Ne.symm he,hn]),inv_one,mul_one]
    have h₁ := ih _ hk ((action B U).act a.val x)
    have h₂ : (action B U).act a.val x - x ∈ total F B U hb :=
      (le_iSup _ i : piece F B U hb i ≤ total F B U hb)
        (one_difference F B U hb hu i g x)
    have h₃ := (total F B U hb).add_mem h₁ h₂
    erw [sub_add_sub_cancel,← (action B U).act_mul,Subgroup.coe_mul,Subgroup.coe_inv,
      mul_inv_cancel_left] at h₃
    exact h₃

include hu in
theorem difference (g : F.kernel) (x : Space B U) :
    (action B U).act g.val x - x ∈ total F B U hb :=
  telescope F B U hb hu (List.finRange F.m) g (fun i h => (h (List.mem_finRange i)).elim) x

end GI.Faithful.Ordinary.Elementary.Slots
