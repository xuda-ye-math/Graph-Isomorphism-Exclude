module

public import GIReduce.LogSquared.Coordinates.Atlas

@[expose] public section

/-!
# Projection from the lifted mixed action onto the original layout
-/

namespace GI.LogSquared.Coordinates


noncomputable section
open GI.Position.Batches.Mixed GI.Vector.Coordinates Equiv
variable {G X ι : Type} [Group G] [Fintype X] [DecidableEq ι]
    (A : Layout G X ι) (w : ι → ℕ) (u p : ℕ)

namespace Atlas
variable {A w u p} (D : Atlas A w u p)

variable [DecidableEq X]

def projection : D.lifted.ambient →* A.ambient where
  toFun g := ⟨⟨fun x => D.read (A.color x) (g.val.base x),g.val.outer⟩,
    (A.ambient_iff _).mpr ⟨D.lifted.color_eq g,fun _ => Subtype.property _,
      D.lifted.letter_sign g⟩⟩
  map_one' := Subtype.ext (Wreath.ext (funext fun x => map_one (D.read (A.color x))) rfl)
  map_mul' g h := by
    refine Subtype.ext (Wreath.ext (funext fun x => ?_) rfl)
    have he : A.color x = A.color (g.val.outer⁻¹ x) := by
      have ha : A.color (g.val.outer (g.val.outer⁻¹ x)) = A.color (g.val.outer⁻¹ x) :=
        D.lifted.color_eq g _
      rwa [Perm.inv_def,Equiv.apply_symm_apply] at ha
    change D.read (A.color x) (g.val.base x * h.val.base (g.val.outer⁻¹ x)) =
      D.read (A.color x) (g.val.base x) * D.read (A.color (g.val.outer⁻¹ x))
        (h.val.base (g.val.outer⁻¹ x))
    rw [map_mul,← he]

variable [DecidableEq G]

def pick (i : ι) (a : A.locals i) : D.groups i :=
  let e := D.chart i
  (e.elements.rows.find? fun g => decide ((e.project g).val = a.val)).getD 1

omit [DecidableEq X] in
theorem pick_spec (i : ι) (a : A.locals i) : (D.chart i).project (D.pick i a) = a := by
  let e := D.chart i
  obtain ⟨g,hg⟩ := e.onto a
  unfold pick
  change e.project ((e.elements.rows.find? fun y => decide ((e.project y).val = a.val)).getD 1) = a
  cases h : e.elements.rows.find? (fun y => decide ((e.project y).val = a.val)) with
  | none =>
    have hn := List.find?_eq_none.mp h g (e.elements.all g)
    simp [hg] at hn
  | some y =>
    have hy := List.find?_some h
    exact Subtype.ext (of_decide_eq_true hy)

def sectionAt (g : A.ambient) : D.lifted.ambient :=
  ⟨⟨fun x => (D.encode (A.color x) (D.pick _ ⟨_,A.local_mem g x⟩)).val,g.val.outer⟩,
    (D.lifted.ambient_iff _).mpr ⟨A.color_eq g,fun _ => Subtype.property _,A.letter_sign g⟩⟩

theorem section_exact (g : A.ambient) : D.projection (D.sectionAt g) = g := by
  refine Subtype.ext (Wreath.ext (funext fun x => ?_) rfl)
  change D.read _ (D.encode (A.color x) (D.pick _ ⟨_,A.local_mem g x⟩)).val = g.val.base x
  rw [D.read_encode,D.pick_spec]

theorem onto : Function.Surjective D.projection := fun g => ⟨_,D.section_exact g⟩

end Atlas
end
end GI.LogSquared.Coordinates

