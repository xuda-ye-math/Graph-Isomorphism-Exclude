module

public import GIMachine.First.Quartic.Projection.Inflation.Solvable.Frame

@[expose] public section

/-!
# Indexed access to ordered actions and displacements

Rows and matrices have varying bit lengths. All action matrices have
the same number of unary fields, determined by the two dimensions of
the coordinate presentation. An index therefore determines an exact
field offset independently of the coefficient sizes.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Solvable

open Formula Image GI.RAM.Quartic

namespace Frame

variable (F : Frame)

def stride := F.N.coords.gens.length * (F.N.coords.tests.length + 1) + 1

theorem matrices_eq :
    F.matrices = Codec.nat.put F.N.gens.length ++ F.N.gens.flatMap (fun g => F.rows (F.images g)) := by
  simp only [matrices, rows, Elimination.rows, values, Codec.list, List.length_map, List.flatMap_map]

theorem skipRows (xs : List F.N.V) (tail : Bits) (k : ℕ) :
    afterFields (xs.flatMap F.row ++ tail) (xs.length * (F.N.coords.tests.length+1) + k) =
      afterFields tail k := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.length_cons,Nat.succ_mul,Nat.add_assoc,Nat.add_left_comm,
      List.flatMap_cons,List.append_assoc]
    exact (Coeff.skip_vector F.N.coords.tests (fun c => c x) _ _).trans ih

theorem skipAction (g : F.N.G) (tail : Bits) (k : ℕ) :
    afterFields (F.rows (F.images g) ++ tail) (F.stride + k) = afterFields tail k := by
  let l := F.images g
  have he : l.length = F.N.coords.gens.length := List.length_map _
  have hw : F.rows l = Codec.nat.put l.length ++ l.flatMap F.row :=
    Coeff.matrix_eq l F.N.coords.tests (fun x c => c x)
  change afterFields (F.rows l ++ tail) _ = _
  rw [hw,List.append_assoc,stride,← he,Nat.succ_add,Restrict.after_succ,F.skipRows]

theorem suffixAction (s : List F.N.G) (i : Fin s.length) :
    ∃ tail, afterFields (s.flatMap (fun g => F.rows (F.images g))) (i.val * F.stride) =
      F.rows (F.images (s.get i)) ++ tail := by
  induction s with
  | nil => exact Fin.elim0 i
  | cons g s ih =>
    cases i using Fin.cases with
    | zero =>
      refine ⟨s.flatMap (fun x => F.rows (F.images x)), ?_⟩
      rw [Fin.val_zero,zero_mul,List.flatMap_cons]
      rfl
    | succ j =>
      rw [Fin.val_succ,Nat.succ_mul,Nat.add_comm,List.flatMap_cons,F.skipAction]
      exact ih j

end Frame

variable {α : Type} {Γ : Context α}

namespace Data

variable {F : α → Frame} (h : Data Γ F)
include h

theorem stride : Num Γ (fun a => (F a).stride) :=
  (h.span.mul (h.width.add (Num.const Γ 1))).add (Num.const Γ 1)

theorem actionAt (i : ∀ a, Fin (F a).N.gens.length) (hi : Num Γ (fun a => (i a).val)) :
    Word Γ (fun a => (F a).rows ((F a).images ((F a).N.gens.get (i a)))) := by
  have hw := h.actions.afterFields ((hi.mul h.stride).add (Num.const Γ 1))
  apply (Restrict.before_word hw (hw.afterFields h.stride)).congr
  intro a
  obtain ⟨tail,he⟩ := (F a).suffixAction (F a).N.gens (i a)
  have hs : afterFields ((F a).rows ((F a).images ((F a).N.gens.get (i a))) ++ tail)
      (F a).stride = tail := (F a).skipAction _ _ 0
  rw [Frame.matrices_eq, Restrict.after_succ, he, hs, Restrict.before_append]

theorem generatorAt (i : ∀ a, Fin (F a).N.gens.length) (hi : Num Γ (fun a => (i a).val)) :
    Scan.Table Γ (fun a => (F a).act ((F a).N.gens.get (i a))) :=
  Atom.Probe.get (l := fun a => (F a).N.gens) (f := fun a => (F a).act) h.gens h.degree
    (i := i) hi

end Data

namespace Input

variable {X : α → Job} (h : Input Γ X)
include h

theorem offsetAt (i : ∀ a, Fin (X a).N.gens.length) (hi : Num Γ (fun a => (i a).val)) :
    Word Γ (fun a => (X a).row ((X a).x.f ((X a).N.gens.get (i a)))) := by
  let j := fun a => (i a).cast (List.length_map (f := (X a).x.f)).symm
  have ht := Elimination.row_at (p := fun a => (X a).p) (V := fun a => (X a).N.V)
    (cs := fun a => (X a).N.coords.tests) (xs := fun a => (X a).N.gens.map (X a).x.f)
    h.toData.width h.offsets (i := j) hi
  apply ht.congr
  intro a
  simp only [j, List.get_eq_getElem, Fin.val_cast, List.getElem_map]

end Input
end GI.RAM.First.Quartic.Inflation.Solvable
