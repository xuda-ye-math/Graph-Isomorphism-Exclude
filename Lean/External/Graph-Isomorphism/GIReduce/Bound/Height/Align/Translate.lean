module

public import GIReduce.Bound.Height.Align.Pairs

@[expose] public section

/-!
# The translated intersection

Translate the first lift of the common upper representative to the
identity. The second representative then belongs to the denominator.
Each projected side can be used independently, since a diagonal pair
is admitted precisely when its two coordinates are admitted.
-/

namespace GI.Faithful.Layer.Slice

variable {d : ℕ} {J : TopBase d} (L : Slice J)
    (w : GeneratorCoset (J.cover.group × J.cover.group))

def translated : Set J.cover.group :=
  (listGroup (L.firstList w) : Set J.cover.group) ∩ RightSet (listGroup (L.secondList w)) (L.shift w)

theorem translated_exact {X Y : Set J.cover.group}
    (hw : w.solutions = pairedSet L.pairMap X Y) :
    X ∩ Y = (fun g => g*w.rep.1) '' L.translated w := by
  rw [translated,L.firstList_exact w hw,L.secondList_exact w hw,L.shift_exact w hw]
  ext g
  constructor
  · intro hg
    have h : (g,g) ∈ w.solutions := hw.symm ▸
      (show (g,g) ∈ pairedSet L.pairMap X Y from ⟨hg.1,hg.2,rfl⟩)
    change (g,g)*w.rep⁻¹ ∈ listGroup w.generators at h
    refine ⟨g*w.rep.1⁻¹,⟨⟨_,h,rfl⟩,?_⟩,inv_mul_cancel_right _ _⟩
    rw [mem_rightSet,mul_inv_rev,inv_inv,← mul_assoc,inv_mul_cancel_right]
    exact ⟨_,h,rfl⟩
  · rintro ⟨g,⟨⟨u,hu,he⟩,⟨v,hv,hf⟩⟩,rfl⟩
    have hx : u*w.rep ∈ pairedSet L.pairMap X Y :=
      hw ▸ (show u*w.rep ∈ w.solutions from (mul_mem_rightSet _ _ _).mpr hu)
    have hy : v*w.rep ∈ pairedSet L.pairMap X Y :=
      hw ▸ (show v*w.rep ∈ w.solutions from (mul_mem_rightSet _ _ _).mpr hv)
    change u.1 = g at he
    change v.2 = g*(w.rep.2*w.rep.1⁻¹)⁻¹ at hf
    have ha : u.1*w.rep.1 ∈ X := hx.1
    have hb : v.2*w.rep.2 ∈ Y := hy.2.1
    rw [he] at ha
    rw [hf,mul_inv_rev,inv_inv,← mul_assoc,inv_mul_cancel_right] at hb
    exact ⟨ha,hb⟩

theorem upper_translate {j : Internal d} (L : Slice j.base)
    (hl : j.cover.denominator ≤ L.group) (z : GeneratorCoset j.cover.group)
    (hz : (L.upperRequest hl).Good (some z)) :
    j.target = (fun g => g*(L.correlation z).rep.1) '' L.translated (L.correlation z) :=
  L.translated_exact _ (L.correlation_exact hl z hz)

end GI.Faithful.Layer.Slice
