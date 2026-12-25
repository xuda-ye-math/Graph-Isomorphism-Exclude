module

public import GITheory.Position.Batches.Mixed.Cut
public import GITheory.Position.Disjoint

@[expose] public section

/-!
# Splitting a kernel element into its two actual restrictions

The sign observations ensure the batch restriction belongs to the
ambient group. Its complement is then an ambient element by division.
The remaining observations fix every discarded letter, so the complement
is supported on exactly the permitted domain.
-/

namespace GI.Position.Batches.Mixed.Layout

open Equiv

universe v

variable {G X : Type v} {ι S : Type*} [Group G] [Fintype X] [DecidableEq X]
  [DecidableEq ι] [Group S] (A : Layout G X ι) (B : Finset X)

abbrev batch := withinBatch A.action B
abbrev complement := withinBatch A.action (A.kept B)

theorem complement_le : A.complement B ≤ (WreathAction.slots A.action).lock B := by
  intro g hg
  apply (WreathAction.slots A.action).mem_lock.mpr
  exact fun x hx => hg x (fun hy => ((A.mem_kept B x).mp hy).1 hx)

theorem clip_mem (p : A.ambient) (h : Stable p.val.outer B)
    (hs : ∀ i, A.letter i → Perm.sign (mask p.val.outer (B ∩ A.fiber i)
      (h.inter (A.stable_fiber (A.color_eq p) _))) = 1) : clip p.val B h ∈ A.ambient := by
  have hc (x) : A.color ((clip p.val B h).outer x) = A.color x := by
    by_cases hx : x ∈ B
    · rw [(clip_in h hx).1,A.color_eq]
    · rw [(clip_out h hx).1]
  refine (A.ambient_iff _).mpr ⟨hc,?_,?_⟩
  · intro x
    by_cases hx : x ∈ B
    · rw [(clip_in h hx).2]
      exact A.local_mem p x
    · rw [(clip_out h hx).2]
      exact Subgroup.one_mem _
  · intro i hi
    exact (congrArg Perm.sign (mask_inter h (A.stable_fiber (A.color_eq p) i))).trans (hs i hi)

variable (p : S →* A.ambient) (hp : ∀ g, Stable (p g).val.outer B)

def part (g : (A.observe B p hp).ker) : A.batch B :=
  ⟨⟨_,A.clip_mem B (p g.val) (hp g.val) (A.observed_sign B p hp g.property)⟩,
    (within_iff A.action B _).mpr fun _ hx => clip_out (hp g.val) hx⟩

theorem remaining_eq (g : (A.observe B p hp).ker) :
    (p g.val * (A.part B p hp g).val⁻¹).val = clip (p g.val).val Bᶜ (hp g.val).compl := by
  apply mul_right_cancel (b := (A.part B p hp g).val.val)
  rw [Subgroup.coe_mul,Subgroup.coe_inv,inv_mul_cancel_right]
  exact (clip_product (hp g.val)).symm

def remaining (g : (A.observe B p hp).ker) : A.complement B :=
  ⟨p g.val * (A.part B p hp g).val⁻¹, by
    apply (within_iff A.action (A.kept B) _).mpr
    intro x hx
    change (p g.val * (A.part B p hp g).val⁻¹).val.outer x = x ∧
      (p g.val * (A.part B p hp g).val⁻¹).val.base x = 1
    rw [A.remaining_eq B p hp g]
    by_cases hi : x ∈ B
    · exact clip_out (hp g.val).compl (by simpa using hi)
    · obtain ⟨h₁,h₂⟩ := clip_in (hp g.val).compl (Finset.mem_compl.mpr hi)
      rw [h₁,h₂]
      exact A.observed_fixed B p hp g.property hi hx⟩

theorem factorization (g : (A.observe B p hp).ker) :
    (A.remaining B p hp g).val * (A.part B p hp g).val = p g.val :=
  inv_mul_cancel_right _ _

theorem split (g : S) (hg : g ∈ (A.observe B p hp).ker) :
    ∃ v : A.complement B, ∃ m : A.batch B, v.val*m.val = p g :=
  ⟨A.remaining B p hp ⟨g,hg⟩,A.part B p hp ⟨g,hg⟩,A.factorization B p hp ⟨g,hg⟩⟩

end GI.Position.Batches.Mixed.Layout
