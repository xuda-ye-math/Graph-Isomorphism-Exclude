module

public import GIReduce.Bound.Height.Rows.Points

@[expose] public section

/-!
# The displayed action and its exact kernel

The signal of a point records which witness elements project
into its symbol. Using predicates on the common cover avoids
any identifications between distinct copies of a simple group.
-/

namespace GI.Faithful.Ordinary.Frame

open GI.Height GI.Height.Compute GI.Faithful.Rows Function

variable {d : ℕ} {j : Internal d} (F : Frame j) (b : Bool)
    (g h : j.cover.group) (p : F.Mark b)

theorem shift_one : F.shift b 1 p = p := by
  apply F.mark_eq b (Subtype.ext (F.axisMove_one p.1.val))
  ext w
  simpa only [map_one,MulAut.one_apply] using F.signal_shift b 1 p w

theorem shift_mul : F.shift b (g*h) p = F.shift b g (F.shift b h p) := by
  apply F.mark_eq b (Subtype.ext (F.axisMove_mul g h p.1.val))
  ext z
  obtain ⟨w,rfl⟩ := (MulAut.conjNormal (g*h) : MulAut F.Total).surjective z
  rw [F.signal_shift,map_mul,MulAut.mul_apply,F.signal_shift,F.signal_shift]

noncomputable def marked : j.cover.group →* Equiv.Perm (F.Mark b) :=
  MonoidHom.mk' (fun g => {
    toFun := F.shift b g
    invFun := F.shift b g⁻¹
    left_inv := fun x => by rw [← F.shift_mul,inv_mul_cancel,F.shift_one]
    right_inv := fun x => by rw [← F.shift_mul,mul_inv_cancel,F.shift_one]
  }) (fun g t => Equiv.ext (F.shift_mul b g t))

theorem marked_slot : (F.marked b g p).1 = F.activeSlots b g p.1 := rfl

theorem fixed_axis (x : F.Axis) (hx : F.axisMove g x = x) :
    ∃ e : MulAut (F.Atom x), ∀ w, e (F.axisMap x w) = F.axisMap x (MulAut.conjNormal g w) := by
  have h : ∃ e : F.Atom x ≃* F.Atom (F.axisMove g x),
      ∀ w, e (F.axisMap x w) = F.axisMap (F.axisMove g x) (MulAut.conjNormal g w) :=
    ⟨F.axisIso g x,F.axisIso_map g x⟩
  rwa [hx] at h

theorem fixed_signal (hm : F.marked b g = 1) (w : F.Total) :
    MulAut.conjNormal g w ∈ F.signal b p ↔ w ∈ F.signal b p := by
  have he : F.shift b g p = p := congrArg (fun u : Equiv.Perm _ => u p) hm
  have hk := F.signal_shift b g p w
  rwa [he] at hk

theorem marked_ker (hm : F.marked b g = 1) (a : F.Active b) (w : F.Total) :
    F.axisMap a.val (MulAut.conjNormal g w) = F.axisMap a.val w := by
  let i : (F.alphabet a.val).Index := ⟨0,(F.alphabet a.val).positive⟩
  have hx : F.axisMove g a.val = a.val :=
    congrArg (fun u : Equiv.Perm (F.Mark b) => (u ⟨a,i⟩).1.val) hm
  obtain ⟨e,he⟩ := F.fixed_axis g a.val hx
  have heq : (F.alphabet a.val).perm e = 1 := by
    apply Equiv.ext
    intro l
    apply (F.alphabet a.val).nodup.injective_get
    rw [Alphabet.get_perm]
    ext t
    obtain ⟨v,rfl⟩ := e.surjective t
    obtain ⟨u,rfl⟩ := F.axis_onto a.val v
    refine (Finset.mem_map' e.toEquiv.toEmbedding).trans ?_
    rw [he]
    exact (F.fixed_signal b g ⟨a,l⟩ hm u).symm
  have he1 : e = 1 := (F.alphabet a.val).faithful (heq.trans (map_one _).symm)
  exact (he w).symm.trans (congrArg (fun f : MulAut _ => f (F.axisMap a.val w)) he1)

end GI.Faithful.Ordinary.Frame

