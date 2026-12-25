module

public import GIMachine.Quartic.Affine.Scalars.Implementation
public import GIMachine.Quartic.Affine.Scalars.Section
public import GIReduce.Bound.Ordinary.TopPrincipal.ChiefSection.Matrices

@[expose] public section

/-!
# Reading a specified ambient lift entry

An index in the quotient order selects the representative stored at
that same position. No enumeration of the quotient type is required.
The lift equations and the matrix readout use a common ambient basis.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Data

open Formula GI.Faithful GI.Vector.Affine GI.RAM.Quartic GI.FiniteAlgebra Image

variable {α : Type} {Γ : Context α} {m : α → ℕ}
variable {p d : α → ℕ} [∀ a, Fact (p a).Prime] {P : α → Type} [∀ a, Fintype (P a)]
    {M : ∀ a, GI.Vector.Affine.Frame.{0,0,0} (p a) (P a) (d a)}
    {u : ∀ a, (M a).G →* Perm (m a)} {x : ∀ a, Job (M a)} (h : Data Γ u x)
    (v : ∀ a, Descent.View (M a) (u a)) (C : ∀ a, (M a).Chief)
    (j : ∀ a, (C a).otherSlots) (ha : ∀ a, 2 ≤ (C a).nativeDim (j a).val)
    (lo : PermList Γ (fun a => ((C a).lower (j a).val).gens.map (u a)))
    (hi : PermList Γ (fun a => ((C a).upper (j a).val).gens.map (u a)))

include h v lo hi ha

theorem representatives :
    PermList Γ (fun a => ((C a).slotOrder (j a).val).map fun x =>
      u a ((C a).slotRep (j a).val x).val) := by
  apply Word.congr (h.elementaryLifts v C j ha lo hi)
  intro a
  apply congrArg (Codec.permutation (m a)).list.put
  change List.map ((u a).comp ((C a).upper (j a).val).group.subtype) _ = _
  rw [← (C a).slotOrder_pick (j a).val,List.map_map]
  rfl

theorem orderLength : Num Γ (fun a => ((C a).slotOrder (j a).val).length) :=
  (h.representatives v C j ha lo hi).count.congr fun _ => List.length_map _

variable {k : ∀ a, Fin ((C a).slotOrder (j a).val).length}
    (hk : Num Γ (fun a => (k a).val))
include hk

theorem representative :
    Scan.Table Γ (fun a => u a ((C a).slotRep (j a).val
      (((C a).slotOrder (j a).val).get (k a))).val) := by
  apply Word.congr ((h.representatives v C j ha lo hi).get h.degree
    (i := fun a => ⟨(k a).val,by rw [List.length_map];exact (k a).isLt⟩) hk)
  intro a
  simp only [List.get_eq_getElem,List.getElem_map]

set_option maxHeartbeats 570000 in
theorem liftEntry {r s : ∀ a, (M a).ambientIndex}
    (hr : Num Γ (fun a => (r a).val)) (hs : Num Γ (fun a => (s a).val)) :
    Word Γ (fun a => Elimination.row (Coordinates.fromBasis (C a).scalarBasis).tests
      ((C a).slotMatrix (j a).val (ha a) (((C a).slotOrder (j a).val).get (k a)) (r a) (s a))) := by
  let g := fun a => ((C a).slotRep (j a).val (((C a).slotOrder (j a).val).get (k a))).val
  have hx := h.nativeLift v C (fun a => (j a).val) lo hi ha g
    (h.representative v C j ha lo hi (k := k) hk)
  exact (h.nativeChart C).matrix_entry h.basis
    (T := fun a => (C a).nativeLift (j a).val (g a) (ha a)) hx (r := r) (s := s) hr hs

end GI.RAM.First.Quartic.Inflation.Affine.Data
