module

public import GIReduce.Bound.Height.Align.Pack

@[expose] public section

/-!
# Characterizing the remaining discrepancy

Translate both coordinates back by the first lift. The result consists
of all original pairs agreeing modulo the intersection of the chosen
layer with the kernel of its conjugation display. No independence
assumption on the two projected subgroups is needed.
-/

namespace GI.Faithful.Layer.Slice

variable {d : ℕ} {J : TopBase d} (L : Slice J)
    (w : GeneratorCoset (J.cover.group × J.cover.group)) {X Y : Set J.cover.group}
    (hw : w.solutions = pairedSet L.pairMap X Y)

theorem agree_pair (u v : J.cover.group) :
    L.pairMap u = L.pairMap v ↔ u*v⁻¹ ∈ L.group := by
  rw [← L.pairMap_ker,MonoidHom.mem_ker,map_mul,map_inv,mul_inv_eq_one]

include hw in
theorem pair_test (R : Slice J) (hr : R.group ≤ L.group) (u v : J.cover.group) :
    (u,v) ∈ pairedSet R.pairMap X Y ↔
      u*w.rep.1⁻¹ ∈ listGroup (L.firstList w) ∧
      v*w.rep.2⁻¹ ∈ listGroup (L.secondList w) ∧ u*v⁻¹ ∈ R.group := by
  rw [L.firstList_exact w hw,L.secondList_exact w hw]
  constructor
  · rintro ⟨hu,hv,hp⟩
    have he := (R.agree_pair u v).mp hp
    have hc : (u,v) ∈ w.solutions := hw.symm ▸
      (show (u,v) ∈ pairedSet L.pairMap X Y from
        ⟨hu,hv,(L.agree_pair _ _).mpr (hr he)⟩)
    change (u,v)*w.rep⁻¹ ∈ listGroup w.generators at hc
    exact ⟨⟨_,hc,rfl⟩,⟨_,hc,rfl⟩,he⟩
  rintro ⟨⟨a,ha,he⟩,⟨c,hc,hf⟩,hp⟩
  have hu : a*w.rep ∈ pairedSet L.pairMap X Y :=
    hw ▸ (show a*w.rep ∈ w.solutions from (mul_mem_rightSet _ _ _).mpr ha)
  have hv : c*w.rep ∈ pairedSet L.pairMap X Y :=
    hw ▸ (show c*w.rep ∈ w.solutions from (mul_mem_rightSet _ _ _).mpr hc)
  have ha' : a.1*w.rep.1 ∈ X := hu.1
  have hc' : c.2*w.rep.2 ∈ Y := hv.2.1
  change a.1 = u*w.rep.1⁻¹ at he
  change c.2 = v*w.rep.2⁻¹ at hf
  rw [eq_mul_inv_iff_mul_eq.mp he] at ha'
  rw [eq_mul_inv_iff_mul_eq.mp hf] at hc'
  exact ⟨ha',hc',(R.agree_pair _ _).mpr hp⟩

end GI.Faithful.Layer.Slice

namespace GI.Faithful.Ordinary.Frame.Stage

open GI.Faithful.Layer

variable {d : ℕ} {j : Internal d} {F : Frame j} {b : Bool} (s : F.Stage b)
    (w : GeneratorCoset (j.cover.group × j.cover.group))
    (R : Slice j.base)

def Remainder : Prop := R.group = s.slice.group ⊓ (F.marked b).ker

theorem remainder_iff (hr : s.Remainder R) (g : j.cover.group) :
    g ∈ R.group ↔ g ∈ s.slice.group ∧ g ∈ (F.marked b).ker := by
  rw [Remainder] at hr
  rw [hr]
  rfl

def undo (p : j.cover.group × j.cover.group) : j.cover.group × j.cover.group :=
  (p.1*w.rep.1,p.2*w.rep.1)

theorem selected_iff {X Y : Set j.cover.group}
    (hw : w.solutions = pairedSet s.slice.pairMap X Y) (hr : s.Remainder R)
    (p : j.cover.group × j.cover.group) :
    p ∈ s.selected w ↔ undo w p ∈ pairedSet R.pairMap X Y := by
  have hle : R.group ≤ s.slice.group := fun g hg => ((s.remainder_iff R hr g).mp hg).1
  have ht : (s.offset w).val.val = w.rep.2*w.rep.1⁻¹ := s.slice.shift_exact w hw
  have he : (p.1*w.rep.1)*(p.2*w.rep.1)⁻¹ = p.1*p.2⁻¹ := by
    rw [mul_inv_rev,← mul_assoc,mul_inv_cancel_right]
  have hv : p.2*(s.offset w).val.val⁻¹ = p.2*w.rep.1*w.rep.2⁻¹ := by
    rw [ht,mul_inv_rev,inv_inv,mul_assoc]
  have hu := s.slice.pair_test w hw R hle (p.1*w.rep.1) (p.2*w.rep.1)
  change undo w p ∈ pairedSet R.pairMap X Y ↔
    p.1*w.rep.1*w.rep.1⁻¹ ∈ listGroup (s.first w) ∧
    p.2*w.rep.1*w.rep.2⁻¹ ∈ listGroup (s.second w) ∧
    (p.1*w.rep.1)*(p.2*w.rep.1)⁻¹ ∈ R.group at hu
  rw [hu,he,← hv,mul_inv_cancel_right,s.remainder_iff R hr]
  constructor
  · exact fun h => ⟨h.1.1,h.1.2.1,h.2,h.1.2.2.2⟩
  exact fun h => ⟨⟨h.1,h.2.1,s.inside h.2.2.1,h.2.2.2⟩,h.2.2.1⟩

theorem selected_exact {X Y : Set j.cover.group}
    (hw : w.solutions = pairedSet s.slice.pairMap X Y) (hr : s.Remainder R) :
    undo w '' s.selected w = pairedSet R.pairMap X Y := by
  ext p
  constructor
  · rintro ⟨q,hq,rfl⟩
    exact (s.selected_iff w R hw hr q).mp hq
  intro h
  let q := (p.1*w.rep.1⁻¹,p.2*w.rep.1⁻¹)
  have he : undo w q = p := Prod.ext (inv_mul_cancel_right _ _) (inv_mul_cancel_right _ _)
  exact ⟨q,(s.selected_iff w R hw hr q).mpr (he.symm ▸ h),he⟩

end GI.Faithful.Ordinary.Frame.Stage
