module

public import GIReduce.LogSquared.Tables.Restricted
public import GIReduce.Vector.Homogeneous.Enumeration.Rigid

@[expose] public section

/-!
# Restricting an aligned pair of blocks to the child image

A lift of every child permutation suffices. The permitted set is
computed before any recursive call. The right operand forces the
outer image condition, even if the transporter moves the parent.
-/

set_option autoImplicit false
namespace GI.LogSquared.Star
open GI.Faithful GI.Tables GI.Tables.Fixed GI.Vector.Homogeneous.Terminal

variable {G L : Type} [Group G] [Group L] {k s n m : ℕ} {μ : G →* L}
    {ρ : RightAction G (Fin n)} {σ : RightAction G (Fin m)}
    (R : Numbered k s G) (p : Layer ρ σ) (a : Fin m)
    (c : Cells G n) (u : G) (l : List (σ.stabilizer a))

def tops := l.map (p.children a).action.toPerm

variable (hl : Image.Covers (p.children a).action l)

include hl in
theorem covers : Covers (p.grid a c u) (tops p a l) (p.children a).action.toPerm.range := by
  intro π
  constructor
  · intro h
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp h
    exact ⟨x,rfl⟩
  rintro ⟨x,rfl⟩
  obtain ⟨y,hy,h⟩ := hl x
  refine List.mem_map.mpr ⟨y,hy,inv_inj.mp ?_⟩
  apply Equiv.Perm.ext
  intro i
  rw [RightAction.inv_toPerm_apply,RightAction.inv_toPerm_apply]
  exact h i

theorem track_outer {w : p.Local a} (h : w ∈ p.track a u) :
    w.outer ∈ (p.children a).action.toPerm.range := by
  obtain ⟨z,rfl⟩ := h
  exact ⟨z,(mul_one _).symm⟩

include hl in
theorem failed (h : allowed (p.grid a c u) (tops p a l) = []) :
    p.table (entries c) a (σ.act a u) = ∅ := by
  rw [← p.block_image a _ u ⟨0,p.positive a⟩]
  apply Set.eq_empty_iff_forall_notMem.mpr
  rintro _ ⟨w,⟨hw,hr⟩,rfl⟩
  have ht := (covers p a c u l hl w.outer).mpr (track_outer p a u hr)
  obtain ⟨b,hb,_⟩ := allowed_complete (p.grid a c u) ht (fun i => ⟨_,hw i⟩)
  rw [h] at hb
  exact List.not_mem_nil hb

variable (z : (p.grid a c u).Assignment) (hz : z ∈ allowed (p.grid a c u) (tops p a l))
    (hc : Rectangle (entries c))

include hl hz hc in
theorem operands :
    (left z (tops p a l)).solutions ∩ (p.right R a u).solutions =
      p.localSet a (entries c) u ∩ p.track a u := by
  rw [p.right_exact]
  ext w
  rw [Set.mem_inter_iff,left_iff z _ _ (p.rectangle a hc u) (covers p a c u l hl) hz w]
  exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,track_outer p a u h.2⟩,h.2⟩⟩

end GI.LogSquared.Star
