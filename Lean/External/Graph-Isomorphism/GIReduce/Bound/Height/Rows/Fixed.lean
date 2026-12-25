module

public import GIReduce.Bound.Height.Rows.Centralizer

@[expose] public section

/-!
# Testing the kernel on one position

The symbols over one position are all fixed if and only if the
corresponding simple coordinate is unchanged on the selected part.
This criterion also identifies individual inner elements through the
trivial center of a nonabelian simple group.
-/

namespace GI.Faithful.Ordinary.Frame

open Subgroup Function

variable {d : ℕ} {j : Internal d} (F : Frame j) (b : Bool)
    (g : j.cover.group) (a : F.Active b)

def FixedAt : Prop := ∀ i, F.marked b g ⟨a,i⟩ = ⟨a,i⟩

theorem fixedAt_move (h : F.FixedAt b g a) : F.axisMove g a.val = a.val :=
  congrArg (fun p : F.Mark b => p.1.val) (h ⟨0,(F.alphabet a.val).positive⟩)

theorem fixedAt_read (h : F.FixedAt b g a) (w : F.Total) :
    F.axisMap a.val (MulAut.conjNormal g w) = F.axisMap a.val w := by
  obtain ⟨e,he⟩ := F.fixed_axis g a.val (F.fixedAt_move b g a h)
  have heq : (F.alphabet a.val).perm e = 1 := by
    apply Equiv.ext
    intro l
    apply (F.alphabet a.val).nodup.injective_get
    rw [GI.Faithful.Rows.Alphabet.get_perm]
    ext t
    obtain ⟨v,rfl⟩ := e.surjective t
    obtain ⟨u,rfl⟩ := F.axis_onto a.val v
    refine (Finset.mem_map' e.toEquiv.toEmbedding).trans ?_
    rw [he]
    have hv := F.signal_shift b g ⟨a,l⟩ u
    rw [show F.shift b g ⟨a,l⟩ = ⟨a,l⟩ from h l] at hv
    exact hv.symm
  have he1 : e = 1 := (F.alphabet a.val).faithful (heq.trans (map_one _).symm)
  exact (he w).symm.trans (congrArg (fun f : MulAut _ => f (F.axisMap a.val w)) he1)

theorem fixedAt_of_read
    (h : ∀ w : F.Total, w ∈ F.partPre (some b) →
      F.axisMap a.val (MulAut.conjNormal g w) = F.axisMap a.val w) :
    F.FixedAt b g a := by
  have hf : F.activeMove b g⁻¹ a = a := by
    apply F.active_distinct b
    apply Subgroup.ext
    intro w
    have ht := F.axisIso_ker g⁻¹ a.val (MulAut.conjNormal g w.val)
    rw [← MulAut.mul_apply,← map_mul,inv_mul_cancel,map_one,MulAut.one_apply,
      h w.val w.property] at ht
    exact ht
  have ha : F.activeSlots b g a = a := by
    have he : (F.activeSlots b g)⁻¹ a = a := by rw [← map_inv]; exact hf
    exact (congrArg (F.activeSlots b g) he.symm).trans ((F.activeSlots b g).apply_symm_apply a)
  obtain ⟨e,he⟩ := F.fixed_axis g a.val (congrArg Subtype.val ha)
  have ht (x : F.Atom a.val) : e x = x := by
    obtain ⟨v,rfl⟩ := F.active_onto b a x
    exact (he v.val).trans (h v.val v.property)
  intro i
  change F.shift b g ⟨a,i⟩ = ⟨a,i⟩
  apply F.mark_eq b (p := F.shift b g ⟨a,i⟩) (q := ⟨a,i⟩) ha
  ext z
  obtain ⟨w,rfl⟩ := (MulAut.conjNormal g : MulAut F.Total).surjective z
  refine (F.signal_shift b g ⟨a,i⟩ w).trans ?_
  change F.axisMap a.val w ∈ (F.alphabet a.val).points.get i ↔
    F.axisMap a.val (MulAut.conjNormal g w) ∈ (F.alphabet a.val).points.get i
  rw [← he,ht]

theorem fixedAt_inner (w : F.Total) :
    F.FixedAt b w.val a ↔ F.axisMap a.val w = 1 := by
  have ht (v : F.Total) :
      F.axisMap a.val (MulAut.conjNormal w.val v) =
        MulAut.conj (F.axisMap a.val w) (F.axisMap a.val v) := by
    change F.axisMap a.val (w * v * w⁻¹) = _
    rw [map_mul,map_mul,map_inv,MulAut.conj_apply]
  constructor
  · intro h
    apply Simple.conj_injective
    rw [map_one]
    ext t
    obtain ⟨v,rfl⟩ := F.axis_onto a.val t
    exact (ht v).symm.trans (F.fixedAt_read b w.val a h v)
  intro hw
  refine F.fixedAt_of_read b w.val a (fun v _ => ?_)
  rw [ht,hw,map_one,MulAut.one_apply]

end GI.Faithful.Ordinary.Frame
