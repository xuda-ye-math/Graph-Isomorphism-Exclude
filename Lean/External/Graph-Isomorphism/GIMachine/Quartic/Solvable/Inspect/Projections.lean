module

public import GIMachine.Quartic.Solvable.Inspect.Clean
public import GIMachine.Quartic.Solvable.Inspect.Cuts
public import GIMachine.Quartic.Solvable.Inspect.Frobenius
public import GIMachine.First.Atom.Number

@[expose] public section

/-!
# Ordered primitive labels of a reduced prime algebra

Starting from the identity, process the fixed basis in reverse order.
Every intermediate state comes from a suffix of the distinct fixed
indices and has at most the number of separating tests many rows.
The final rows carry the primitive labels in their actual source order.
-/

namespace GI.RAM.Quartic.Inspect

open Formula GI.FiniteAlgebra Elimination First.Image

section

variable {p : ℕ} [Fact p.Prime] {A : Type} [CommRing A] [Algebra (ZMod p) A]
    [DecidableEq A] [Finite A] [IsReduced A] (a : Coordinates (ZMod p) A)

theorem label_values : (Solvable.labels a).map Subtype.val = Solvable.projections a := by
  rw [Solvable.labels,List.map_map]
  exact List.attach_map_subtype_val _

theorem distinct : (Solvable.labels a).Nodup :=
  List.Nodup.of_map Subtype.val ((label_values a).symm ▸ Solvable.projections_nodup a)

theorem size [Fintype (Label A)] : (Solvable.labels a).length = Fintype.card (Label A) :=
  First.Atom.View.list_size _ (distinct a) (Solvable.labels_full a)

end

namespace Visible

variable {α : Type} {Γ : Context α} {p : α → ℕ} [∀ i, Fact (p i).Prime]
    {A : α → Type} [∀ i, CommRing (A i)] [∀ i, Algebra (ZMod (p i)) (A i)]
    [∀ i, DecidableEq (A i)] [∀ i, Finite (A i)] [∀ i, IsReduced (A i)]
    {a : ∀ i, Coordinates (ZMod (p i)) (A i)} (h : Visible Γ a)

include h

theorem projections : Word Γ (fun i => rows (a i).tests (Solvable.projections (a i))) := by
  let f := fun i => Solvable.fixedRows (a i)
  let l := fun i => List.finRange (f i).length
  let state := fun i => Solvable.splitList (p := p i) (f i).get
  have n : Num Γ (fun i => (l i).length) :=
    (count h.fixedRows).congr (fun _ => List.length_finRange.symm)
  have start : Word Γ (fun i => rows (a i).tests (state i [])) := by
    have z := equal a (fun _ => 1) (fun _ => 0) h.one h.zero
    apply (Word.iteEq z (Num.const _ 1) (empty (fun i => (a i).tests)) (singleton h.one)).congr
    intro i
    simp only [bit_eq]
    unfold state
    rw [Solvable.splitList]
    split <;> rfl
  apply backward a l state h.prime h.width n start h.width
  · intro i j
    exact Solvable.splitList_bound (a i) _ (List.nodup_finRange _).drop
  intro β Δ e inc j hj prev
  let k := fun z => (l (e z)).get (j z)
  have hk : Num Δ (fun z => (k z).val) := by
    apply hj.congr
    intro z
    simp only [k,l,List.get_eq_getElem,List.getElem_finRange]
    rfl
  have b := h.weaken inc
  have x := row_at (Γ := Δ) (p := fun z => p (e z)) (V := fun z => A (e z))
    (cs := fun z => (a (e z)).tests) (xs := fun z => f (e z)) (i := k)
    b.width (h.fixedRows.weaken inc) hk
  let y := fun z => state (e z) ((l (e z)).drop ((j z).val+1))
  have choices := b.candidates (fun z => (f (e z)).get (k z)) y x prev
  apply (b.clean (fun z => (y z).flatMap (Solvable.cuts (p (e z))
    ((f (e z)).get (k z)))) choices).congr
  intro z
  unfold state
  rw [Solvable.splitList]
  rfl

theorem labels :
    Word Γ (fun i => rows (a i).tests ((Solvable.labels (a i)).map Subtype.val)) :=
  h.projections.congr (fun i => congrArg (rows (a i).tests) (label_values (a i)).symm)

theorem cardinal [∀ i, Fintype (Label (A i))] :
    Num Γ (fun i => Fintype.card (Label (A i))) :=
  (count h.projections).congr fun i => by
    rw [← label_values,List.length_map,size]

end Visible
end GI.RAM.Quartic.Inspect
