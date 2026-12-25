module

public import GIReduce.Bound.LogSquared.Marks.Keep

@[expose] public section

/-!
# Tracking a regular symbol

Membership in a signal tests equality in one simple group. The
transport only needs a single isomorphism of the two factors.
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Marks
open GI.Height GI.Faithful GI.Faithful.Ordinary GI.Faithful.Rows
open GI.Tables.Fixed GI.Simple
variable {d : ℕ} {j : Internal d} (F : Frame j) (b : Bool)

variable (a : F.Active b) (h : letters (F.Atom a.val) < 9) (x : F.Atom a.val)

theorem signal (v : F.Total) :
    v ∈ F.signal b (single F b a h x) ↔ F.axisMap a.val v = x := by
  change F.axisMap a.val v ∈ (F.alphabet a.val).points.get
    ((F.alphabet a.val).lookup {x} (((F.alphabet a.val).small h _).mpr ⟨x,rfl⟩)) ↔ _
  rw [Alphabet.at_lookup,Finset.mem_singleton]

theorem move (g : j.cover.group) (y : F.Active b) (k : letters (F.Atom y.val) < 9)
    (ha : F.activeSlots b g a = y) (e : F.Atom a.val ≃* F.Atom y.val)
    (he : ∀ v, e (F.axisMap a.val v) = F.axisMap y.val (MulAut.conjNormal g v)) :
    F.marked b g (single F b a h x) = single F b y k (e x) := by
  apply F.mark_eq b ha
  ext z
  obtain ⟨v,rfl⟩ := (MulAut.conjNormal g : MulAut F.Total).surjective z
  refine (F.signal_shift b g _ v).trans ?_
  rw [signal,signal,← he,e.injective.eq_iff]

theorem fixed (g : j.cover.group) (ha : F.activeSlots b g a = a) :
    ∃ e : MulAut (F.Atom a.val),
      F.marked b g (single F b a h x) = single F b a h (e x) := by
  obtain ⟨e,he⟩ := F.fixed_axis g a.val (congrArg Subtype.val ha)
  exact ⟨e,move F b a h x g a h ha e he⟩

theorem inner (v : F.Total) :
    F.marked b v.val (single F b a h x) =
      single F b a h ((MulAut.conj (F.axisMap a.val v)) x) := by
  have ha : F.activeSlots b v.val a = a := Subtype.ext
    (congrArg (fun u : Equiv.Perm _ => u a.val) (MonoidHom.mem_ker.mp (F.axes_inner v.property)))
  apply move F b a h x _ a h ha
  intro z
  change _ = F.axisMap a.val (v*z*v⁻¹)
  rw [MulAut.conj_apply,map_mul,map_mul,map_inv]

theorem seed_kept : Keep F b (seed F b (anchor F b a) ((letters_anchor F b a).trans_lt h)) := by
  have he : anchor F b (anchor F b a) = anchor F b a := by
    obtain ⟨g,hg⟩ := reaches F b a
    exact (stable F b (anchor F b a) g).symm.trans (by rw [hg])
  unfold Keep
  change ∀ k : letters (F.Atom (anchor F b (anchor F b a)).val) < 9,
    Same F b (seed F b (anchor F b (anchor F b a)) k)
      (seed F b (anchor F b a) ((letters_anchor F b a).trans_lt h))
  rw [he]
  exact fun _ => ⟨1,by rw [map_one,Equiv.Perm.one_apply]⟩

theorem has_single :
    ∃ z : F.Atom a.val, z ≠ 1 ∧ Keep F b (single F b a h z) := by
  let r := anchor F b a
  have hr := (letters_anchor F b a).trans_lt h
  obtain ⟨g,hg⟩ := reaches F b a
  have ex : ∃ e : F.Atom r.val ≃* F.Atom a.val,
      ∀ v, e (F.axisMap r.val v) = F.axisMap a.val (MulAut.conjNormal g v) := by
    have H : ∃ e : F.Atom r.val ≃* F.Atom (F.activeSlots b g r).val,
        ∀ v, e (F.axisMap r.val v) =
          F.axisMap (F.activeSlots b g r).val (MulAut.conjNormal g v) :=
      ⟨F.axisIso g r.val,F.axisIso_map g r.val⟩
    rw [show F.activeSlots b g r = a from hg] at H
    exact H
  obtain ⟨e,he⟩ := ex
  refine ⟨e (tag F r.val hr),fun eq => nontrivial F r.val hr (e.injective (eq.trans (map_one e).symm)),?_⟩
  rw [← move F b r hr _ g a h hg e he]
  exact forward F b _ g (seed_kept F b a h)

end GI.LogSquared.Marks
end
