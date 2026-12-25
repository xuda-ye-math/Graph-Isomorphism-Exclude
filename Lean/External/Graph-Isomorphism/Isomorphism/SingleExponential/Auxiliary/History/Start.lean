module

public import Isomorphism.SingleExponential.Auxiliary.History.Coordinates
public import Isomorphism.SingleExponential.Auxiliary.Basis.Transport

@[expose] public section

/-!
# Ordered lifts from projection data

Evaluate the saved operator of each lift at the original vector.
The resulting rows are in the range of the regular representation.
Pulling them back produces the exact two lift lists of the first record.
-/

noncomputable section

namespace GI.RAM.Auxiliary.SingleExponential.Double.Site.Prepared

open Formula First First.Image GI.Faithful GI.RAM.Quartic
open GI.Auxiliary.SingleExponential GI.FiniteAlgebra Module MulOpposite
open GI.Auxiliary.SingleExponential.Recursion GI.Auxiliary.SingleExponential.Model
open GI.Position.Batches GI.Auxiliary.Projection BasisRAM
open scoped GI.RAM.Auxiliary.SingleExponential.Double.Job
open GI.Auxiliary.Common GI.Auxiliary.Common.Regular

section

variable {F V M G : Type} [Field F] [AddCommGroup V] [Module F V]
    [Ring M] [Algebra F M] [Group G] [Finite M] [Finite (RowEnd F V)]
    {R : Regular F V M} {A : Side F G V} (s : R.Supports A)
    {U : Submodule F V} (e : R.read.range = U) (l : A.Lifts U)

private theorem image_rows : (s.start e l).rows.map R.read =
    l.matrices.map (fun T => T.unop R.x) := by
  simp only [Supports.start,Supports.Lifts.rows,Supports.imagePairs,Side.Lifts.matrices,
    List.map_map,Function.comp_def]
  rw [← List.attach_map_val (l := l.pairs) (f := fun z => (A.matrix z).val.unop R.x)]
  apply List.map_congr_left
  intro z _
  exact R.at_x ⟨_,s.in_D e (l.valid _ z.property)⟩

end

section

variable {α : Type} {Γ : Formula.Context α} {p m n : α → ℕ} [∀ i, Fact (p i).Prime]
    {V : α → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module (ZMod (p i)) (V i)]
    {M : α → Type} [∀ i, Ring (M i)] [∀ i, Algebra (ZMod (p i)) (M i)]
    {G : α → Type} [∀ i, Group (G i)]
    [∀ i, Finite (M i)] [∀ i, Finite (RowEnd (ZMod (p i)) (V i))]
    {R : ∀ i, Regular (ZMod (p i)) (V i) (M i)}
    {A : ∀ i, Side (ZMod (p i)) (G i) (V i)}
    {b : ∀ i, Basis (Fin (n i)) (ZMod (p i)) (V i)}
    {a : ∀ i, Basis (Fin (m i)) (ZMod (p i)) (M i)}
    (s : ∀ i, (R i).Supports (A i))
    {U : ∀ i, Submodule (ZMod (p i)) (V i)} (e : ∀ i, (R i).read.range = U i)
    (l : ∀ i, (A i).Lifts (U i))

private theorem start_rows (r : BasisRAM.Map Γ a b (fun i => (R i).read))
    (hx : Word Γ (fun i => vector (b i) (R i).x))
    (hl : Word Γ (fun i => matrix (rowEndBasis (b i)) (l i).matrices)) :
    Word Γ (fun i => matrix (a i) ((s i).start (e i) (l i)).rows) := by
  let k := fun i => (l i).matrices.length
  apply r.pullRows (fun i => (R i).faithful)
  have hh := (r.target.liftFin k).eval _ (r.target.endBasis.entries hl) _ (hx.liftFin k)
  have hm := list_map (l := fun i => (l i).matrices)
    (f := fun i T => T.unop (R i).x) (Elimination.count hl) hh
  exact hm.congr fun i => congrArg (matrix (b i)) (image_rows (s i) (e i) (l i)).symm

end

attribute [local instance] GI.Auxiliary.Projection.Common.finite

namespace Visible

variable {α β : Type} {Γ : Formula.Context α} {Δ : Formula.Context β} {w : α → Site}
    {t : ∀ i, (w i).Prepared} (h : Visible Γ w t)
include h

theorem initial_target :
    Word Γ (fun i => vector (t i).first.common (t i).common.targetUnit.val) := by
  apply h.read.back (fun i => (t i).model.faithful) (fun i => (t i).common.targetUnit.val)
  exact h.common.live.parts.1.congr fun i => congrArg (vector (w i).j.b) (t i).common.image.symm

theorem initial_left :
    Word Γ (fun i => matrix (t i).first.common (t i).initial.2.val.first.rows) := by
  let l := fun i => (t i).common.records.left.lifts
  exact start_rows (fun i => (t i).first.support)
    (fun i => (t i).common.range_left (w i).j.b (w i).leftBasis.2)
    l h.read h.route.input.source (ProjectionRAM.saved_parts h.common.live.parts.2.1).2

theorem initial_right :
    Word Γ (fun i => matrix (t i).second.common (t i).initial.2.val.second.rows) := by
  let r := fun i => (t i).common.records.right.lifts
  exact start_rows (fun i => (t i).second.support)
    (fun i => (t i).model.flip_range.trans
      ((t i).common.range_right (w i).j.b (w i).leftBasis.2))
    r h.other h.route.input.source (ProjectionRAM.saved_parts h.common.live.parts.2.2).2

theorem initial : Word Γ (fun i => (t i).packet (t i).initial) :=
  Stored.word (w := w) (t := t) (u := fun i => (t i).initial.2.val)
    ⟨h.read.source.basis,h.initial_target,h.initial_left,h.initial_right⟩

end Visible

end GI.RAM.Auxiliary.SingleExponential.Double.Site.Prepared
