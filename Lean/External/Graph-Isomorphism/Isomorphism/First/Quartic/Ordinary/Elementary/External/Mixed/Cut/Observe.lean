module

public import GIReduce.Position.Batches.Mixed.Roster

@[expose] public section

/-!
# Factorization characterizes the cut kernel
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.Cut

open GI.Position.Batches GI.Position.Batches.Mixed

open Equiv

variable {G X ι S : Type} [Group G] [Group S] [Fintype X] [DecidableEq X]
    [DecidableEq ι] (A : Layout G X ι) (B : Finset X)

theorem tiny (i : A.cut B) {x : X} (h : x ∈ A.tiny B i.val) :
    x ∉ B ∧ x ∉ A.kept B := by
  have hi : A.letter i.val := (Finset.mem_filter.mp i.property).2
  rw [Layout.tiny] at h
  split at h
  · rename_i hlt
    obtain ⟨he,hx⟩ := Finset.mem_sdiff.mp h
    have eq := (A.mem_fiber _ _).mp he
    refine ⟨hx,fun hy => ?_⟩
    have hm := ((A.mem_kept B x).mp hy).2
    rw [eq] at hm
    exact hlt.not_ge (hm hi)
  · simp at h

variable (p : S →* A.ambient) (hp : ∀ g, Stable (p g).val.outer B)
    (g : S) (m : A.batch B) (v : A.complement B)
    (eq : v.val * m.val = p g)

include eq

theorem masked (i : A.cut B) :
    mask (p g).val.outer (B ∩ A.fiber i.val)
      ((hp g).inter (A.stable_fiber (A.color_eq (p g)) _)) =
    mask m.val.val.outer (A.fiber i.val) (A.stable_fiber (A.color_eq m.val) _) := by
  ext x
  by_cases hf : x ∈ A.fiber i.val
  · rw [mask_in _ hf]
    by_cases hx : x ∈ B
    · rw [mask_in _ (Finset.mem_inter.mpr ⟨hx,hf⟩),← eq,Subgroup.coe_mul,
        Wreath.mul_outer,Perm.mul_apply]
      have hm : m.val.val.outer x ∈ B := (moved_mem A.action B m x).mpr hx
      exact ((within_iff A.action (A.kept B) v.val).mp v.property _
        (fun h => ((A.mem_kept B _).mp h).1 hm)).1
    · rw [mask_out _ (fun h => hx (Finset.mem_inter.mp h).1)]
      exact ((within_iff A.action B _).mp m.property x hx).1.symm
  rw [mask_out _ hf,mask_out _ (fun h => hf (Finset.mem_inter.mp h).2)]

theorem observed : g ∈ (A.observe B p hp).ker := by
  apply MonoidHom.mem_ker.mpr
  funext i
  apply Prod.ext
  · change Perm.sign (mask (p g).val.outer (B ∩ A.fiber i.val)
      ((hp g).inter (A.stable_fiber (A.color_eq (p g)) _))) = 1
    rw [masked A B p hp g m v eq]
    exact A.letter_sign m.val _ (Finset.mem_filter.mp i.property).2
  · apply Perm.ext
    intro x
    apply Subtype.ext
    change (p g).val.outer x.val = x.val
    obtain ⟨hx,hy⟩ := tiny A B i x.property
    have hm : m.val.val.outer x.val = x.val := ((within_iff A.action B _).mp m.property _ hx).1
    rw [← eq,Subgroup.coe_mul,Wreath.mul_outer,Perm.mul_apply,hm]
    exact ((within_iff A.action (A.kept B) _).mp v.property _ hy).1

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.Cut

