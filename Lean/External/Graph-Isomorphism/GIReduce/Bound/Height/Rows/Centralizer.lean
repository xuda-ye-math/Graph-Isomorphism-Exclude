module

public import GIReduce.Bound.Height.Rows.Lift

@[expose] public section

/-!
# The kernel of the scheduled conjugation display

The point permutation is trivial precisely when each element of the
selected part is fixed by conjugation modulo the original denominator.
No faithfulness of the permutation cover of the quotient is needed.
-/

namespace GI.Faithful.Ordinary.Frame

open Subgroup Function

variable {d : ℕ} {j : Internal d} (F : Frame j) (b : Bool) (g : j.cover.group)

theorem active_eq {v w : F.Total} (hv : v ∈ F.partPre (some b))
    (hw : w ∈ F.partPre (some b)) :
    (∀ a : F.Active b, F.axisMap a.val v = F.axisMap a.val w) ↔
      j.cover.project v.val = j.cover.project w.val := by
  have he := F.active_zero b ((F.partPre (some b)).mul_mem hv
    ((F.partPre (some b)).inv_mem hw))
  simpa only [map_mul,map_inv,mul_inv_eq_one,Subgroup.coe_mul,Subgroup.coe_inv] using he

theorem fix_active
    (h : ∀ a : F.Active b, ∀ w ∈ F.partPre (some b),
      F.axisMap a.val (MulAut.conjNormal g w) = F.axisMap a.val w) (a : F.Active b) :
    F.activeMove b g a = a := by
  apply F.active_distinct b
  apply Subgroup.ext
  intro w
  change F.axisMap (F.activeMove b g a).val w.val = 1 ↔ F.axisMap a.val w.val = 1
  rw [← h _ _ w.property]
  exact F.axisIso_ker g a.val w.val

theorem fix_value
    (h : ∀ a : F.Active b, ∀ w ∈ F.partPre (some b),
      F.axisMap a.val (MulAut.conjNormal g w) = F.axisMap a.val w)
    (a : F.Active b) (w : F.Total) :
    F.axisMap a.val (MulAut.conjNormal g w) = F.axisMap a.val w := by
  have hf := F.fix_active b g h a
  obtain ⟨e,he⟩ := F.fixed_axis g a.val (congrArg Subtype.val hf)
  have ht (x : F.Atom a.val) : e x = x := by
    obtain ⟨v,rfl⟩ := F.active_onto b a x
    change e (F.axisMap a.val v.val) = F.axisMap a.val v.val
    exact (he v.val).trans (h a v.val v.property)
  exact (he w).symm.trans (ht _)

theorem fix_marks
    (h : ∀ a : F.Active b, ∀ w ∈ F.partPre (some b),
      F.axisMap a.val (MulAut.conjNormal g w) = F.axisMap a.val w) :
    F.marked b g = 1 := by
  apply Equiv.ext
  intro p
  have hf := F.fix_active b g h p.1
  change F.shift b g p = p
  apply F.mark_eq b (p := F.shift b g p) (q := p) hf
  ext z
  obtain ⟨w,rfl⟩ := (MulAut.conjNormal g : MulAut F.Total).surjective z
  refine (F.signal_shift b g p w).trans ?_
  change F.axisMap p.1.val w ∈ (F.alphabet p.1.val).points.get p.2 ↔
    F.axisMap p.1.val (MulAut.conjNormal g w) ∈ (F.alphabet p.1.val).points.get p.2
  rw [F.fix_value b g h]

theorem marked_iff :
    F.marked b g = 1 ↔ ∀ w : j.cover.group, w ∈ (F.partSlice (some b)).group →
      j.cover.project (g * w * g⁻¹) = j.cover.project w := by
  have hc (w : F.Total) (hw : w ∈ F.partPre (some b)) :
      MulAut.conjNormal g w ∈ F.partPre (some b) :=
    (F.partSlice (some b)).normal.conj_mem _ hw g
  constructor
  · intro hm w hw
    let v : F.Total := ⟨w,F.partSlice_le _ hw⟩
    exact (F.active_eq b (hc v hw) hw).mp (fun a => F.marked_ker b g hm a v)
  intro h
  exact F.fix_marks b g fun a w hw => (F.active_eq b (hc w hw) hw).mpr (h w.val hw) a

theorem marked_centralizer :
    (F.marked b).ker = (centralizer (((F.partSlice (some b)).group.map
      j.cover.project : Subgroup _) : Set j.cover.denote)).comap j.cover.project := by
  ext g
  rw [MonoidHom.mem_ker,F.marked_iff,Subgroup.mem_comap,mem_centralizer_iff]
  constructor
  · intro h _ hw
    obtain ⟨w,hw,rfl⟩ := hw
    have he := h w hw
    rw [map_mul,map_mul,map_inv,mul_inv_eq_iff_eq_mul] at he
    exact he.symm
  intro h w hw
  rw [map_mul,map_mul,map_inv,mul_inv_eq_iff_eq_mul]
  exact (h _ (mem_map_of_mem _ hw)).symm

theorem marked_full : j.cover.denominator ≤ (F.marked b).ker := by
  rw [F.marked_centralizer]
  exact j.cover.ker_project.ge.trans (j.cover.project.ker_le_comap _)

end GI.Faithful.Ordinary.Frame
