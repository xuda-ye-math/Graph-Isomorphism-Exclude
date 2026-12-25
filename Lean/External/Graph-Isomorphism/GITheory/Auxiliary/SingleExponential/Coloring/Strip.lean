module

public import GITheory.Auxiliary.SingleExponential.Coloring.Top

@[expose] public section

/-!
# Passing the orbit comparison to a kernel

For any fixed bottom paint, compare the images of its two stabilizers
on the block set by induction. Correcting the quotient action of one
match now produces a match in the kernel. This argument uses actual
elements throughout, so no strict orbit-size comparisons are needed.
-/

namespace GI.Auxiliary.SingleExponential.Coloring

open Equiv

def Detects (X : Type*) [Fintype X] [DecidableEq X] :=
  ∀ J K : Subgroup (Perm X), K ≤ J → Simulates J K (2000*Fintype.card X) → J ≤ K

theorem recover {A : Type*} [Group A] {H : Subgroup A} {g k : A}
    (hg : g ∈ H) (hh : k⁻¹*g ∈ H) : k ∈ H := by
  simpa using H.mul_mem hg (H.inv_mem hh)

namespace Towers

variable {X : Type*} [Fintype X] [DecidableEq X]
  {J K : Subgroup (Perm X)} {b : Finset (Finset X)} (T : Towers J b)
  (hK : K ≤ J) (h : Simulates J K (2000*Fintype.card X)) (ih : Detects b)

include hK h ih in
theorem stabilize (d : Paint X) (hd : cost d ≤ 400*Fintype.card X) :
    T.image (oriented d) ≤ T.image (K ⊓ oriented d) := by
  apply ih _ _ (T.image_mono inf_le_right)
  obtain ⟨e,he⟩ := T.representatives
  rintro c hc _ ⟨g,hg,rfl⟩
  obtain ⟨k,hk,hs⟩ := h (blend d (transfer e c)) (by
    rw [blend_cost,transfer_cost]
    have := T.half
    omega) g.val g.property
  obtain ⟨hs,ht⟩ := blend_le _ _ hs
  let l : J := ⟨k,hK hk⟩
  refine ⟨T.act l,⟨l,⟨hk,recover hg hs⟩,rfl⟩,?_⟩
  rw [← map_inv,← map_mul]
  exact T.project he ht

include hK h ih in
theorem bottom : Simulates T.kernel (K ⊓ T.kernel) (400*Fintype.card X) := by
  intro d hd g hg
  obtain ⟨k,hk,hs⟩ := h d (by omega) g (T.kernel_le hg)
  let u : J := ⟨k⁻¹*g,J.mul_mem (J.inv_mem (hK hk)) (T.kernel_le hg)⟩
  obtain ⟨l,hl,he⟩ := T.stabilize hK h ih d hd (show T.act u ∈ T.image (oriented d) from
    ⟨u,hs,rfl⟩)
  change l.val ∈ K ⊓ oriented d at hl
  have hm : l.val⁻¹ * (k⁻¹*g) ∈ T.kernel := by
    refine ⟨l⁻¹*u,MonoidHom.mem_ker.mpr ?_,rfl⟩
    rw [map_mul,map_inv,he,inv_mul_cancel]
  rw [← mul_assoc,← mul_inv_rev] at hm
  exact ⟨k*l.val,⟨K.mul_mem hk hl.1,recover hg hm⟩,by
    rw [mul_inv_rev,mul_assoc]
    exact (oriented d).mul_mem ((oriented d).inv_mem hl.2) hs⟩

include hK h ih in
theorem complete (hb : T.kernel ≤ K) : J ≤ K := by
  intro g hg
  let u : J := ⟨g,hg⟩
  obtain ⟨e,he⟩ := T.representatives
  have him : T.image ⊤ ≤ T.image K := by
    apply ih _ _ (T.image_mono le_top)
    rintro c hc _ ⟨a,_,rfl⟩
    obtain ⟨k,hk,ht⟩ := h (transfer e c) (by
      rw [transfer_cost]
      have := T.half
      omega) a.val a.property
    let l : J := ⟨k,hK hk⟩
    refine ⟨T.act l,⟨l,hk,rfl⟩,?_⟩
    rw [← map_inv,← map_mul]
    exact T.project he ht
  obtain ⟨k,hk,hact⟩ := him (show T.act u ∈ T.image ⊤ from ⟨u,Subgroup.mem_top _,rfl⟩)
  have hm : k.val⁻¹*g ∈ T.kernel := by
    refine ⟨k⁻¹*u,MonoidHom.mem_ker.mpr ?_,rfl⟩
    rw [map_mul,map_inv,hact,inv_mul_cancel]
  have := K.mul_mem (show k.val ∈ K from hk) (hb hm)
  simpa using this

end Towers
end GI.Auxiliary.SingleExponential.Coloring
