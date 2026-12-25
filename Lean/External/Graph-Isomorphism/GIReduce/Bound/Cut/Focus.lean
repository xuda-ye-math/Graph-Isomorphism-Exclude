module

public import GIReduce.Bound.Cut.Promote

@[expose] public section

/-!
# Projections to the terminal factors

A kernel permutation can be restricted to one cell by using the
identity elsewhere. This computes the projection without recovering
an assignment of elements of the original kernel.
-/

namespace GI.Faithful.Terminal

open GI.Bound

variable {d : ℕ} {x : Input d} {p : Monomial} (t : Terminal x p)

abbrev Base := t.topMap.ker

def assigned (f : Fin t.m → t.K) : t.Base := ⟨t.join f,t.topMap_join f⟩

theorem assigned_surjective : Function.Surjective t.assigned := by
  intro k
  have hk : k.val ∈ t.topMap.ker := k.property
  rw [t.topMap_ker] at hk
  obtain ⟨f,hf⟩ := hk
  exact ⟨f,Subtype.ext hf⟩

theorem base_fixed (k : t.Base) (i : Fin x.degree) :
    t.cell (k.val.val i) = t.cell i := by
  have hk : t.topMap k.val = 1 := k.property
  rw [← t.topMap_apply,hk,Equiv.Perm.one_apply]

def slice (a : Fin t.m) (k : t.Base) (i : Fin x.degree) :=
  if t.cell i = a then k.val.val i else i

theorem slice_fixed (a : Fin t.m) (k : t.Base) (i : Fin x.degree) :
    t.cell (t.slice a k i) = t.cell i := by
  unfold slice
  split
  · exact t.base_fixed k i
  · rfl

theorem slice_one (a : Fin t.m) (i : Fin x.degree) : t.slice a 1 i = i := by
  unfold slice
  split <;> rfl

theorem slice_mul (a : Fin t.m) (k l : t.Base) (i : Fin x.degree) :
    t.slice a (k*l) i = t.slice a k (t.slice a l i) := by
  change _ = if t.cell (t.slice a l i) = a then _ else _
  rw [t.slice_fixed]
  by_cases h : t.cell i = a <;> simp only [slice,h,ite_true,ite_false]
  rfl

def isolate (a : Fin t.m) : t.Base →* Equiv.Perm (Fin x.degree) where
  toFun k :=
    { toFun := t.slice a k
      invFun := t.slice a k⁻¹
      left_inv i := by rw [← t.slice_mul, inv_mul_cancel, t.slice_one]
      right_inv i := by rw [← t.slice_mul, mul_inv_cancel, t.slice_one] }
  map_one' := Equiv.ext (t.slice_one a)
  map_mul' k l := Equiv.ext (t.slice_mul a k l)

theorem single_apply (a : Fin t.m) (u : t.K) (i : Fin x.degree) :
    (t.single a u).val i = if t.cell i = a then u.val.val i else i := by
  change t.patch (Pi.mulSingle a u) i = _
  rw [t.patch_apply]
  by_cases he : t.cell i = a
  · rw [ite_eq_left he,he,Pi.mulSingle_eq_same]
  rw [ite_eq_right he,Pi.mulSingle_eq_of_ne he]
  rfl

theorem isolate_assigned (a : Fin t.m) (f : Fin t.m → t.K) :
    t.isolate a (t.assigned f) = (t.single a (f a)).val := by
  apply Equiv.ext
  intro i
  rw [t.single_apply]
  change (if t.cell i = a then t.patch f i else i) = _
  rw [t.patch_apply]
  split
  · rename_i h
    rw [h]
  · rfl

def focus (a : Fin t.m) : t.Base →* t.extended :=
  (t.isolate a).codRestrict t.extended (by
    intro k
    obtain ⟨f,rfl⟩ := t.assigned_surjective k
    rw [t.isolate_assigned]
    exact Subtype.property _)

theorem focus_apply (a : Fin t.m) (k : t.Base) (i : Fin x.degree) :
    (t.focus a k).val i = if t.cell i = a then k.val.val i else i := rfl

theorem focus_assigned (a : Fin t.m) (f : Fin t.m → t.K) :
    t.focus a (t.assigned f) = t.single a (f a) := Subtype.ext (t.isolate_assigned a f)

theorem focus_range (a : Fin t.m) : (t.focus a).range = (t.single a).range := by
  ext b
  constructor
  · rintro ⟨k,rfl⟩
    obtain ⟨f,rfl⟩ := t.assigned_surjective k
    exact ⟨_,(t.focus_assigned a f).symm⟩
  · rintro ⟨u,rfl⟩
    exact ⟨_,t.focus_assigned a (fun _ => u)⟩

theorem focus_pointwise (a : Fin t.m) (k : t.Base)
    (h : ∀ i, t.cell i = a → k.val.val i = i) : t.focus a k = 1 := by
  apply Subtype.ext
  apply Equiv.ext
  intro i
  rw [t.focus_apply]
  split
  · exact h _ ‹_›
  · rfl

end GI.Faithful.Terminal
