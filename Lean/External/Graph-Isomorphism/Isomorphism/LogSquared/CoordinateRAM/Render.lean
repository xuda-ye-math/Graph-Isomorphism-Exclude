module

public import Isomorphism.LogSquared.CoordinateRAM.Shift

@[expose] public section

/-! # The chief table from one-column actions and singleton stabilizer calls -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic
open GI.LogSquared.Wide.Wire.RecoveryPlay
open GI.LogSquared.Models

variable {α : Type} {Γ : Formula.Context α}


section
variable {y : α → ChiefJob}
    (h : ChartData Γ y) (l : Columns Γ y)
    (i j : ∀ b, Index (y b))
    (hi : Num Γ (fun b => (i b).val)) (hj : Num Γ (fun b => (j b).val))

variable (f : FixedVisible) (q : ∀ b, (y b).N.VectorPair)
    (hl : Word Γ (fun b => (y b).row (q b).source))
    (hr : Word Γ (fun b => (y b).row (q b).target))

include h l hi hj f hl hr


theorem entry :
    Word Γ (fun b => Solvable.reply (y b).act ((grid (y b) (q b)).cell (i b) (j b))) := by
  refine cases_word (noMover h l i j hi hj) ?_ ?_
  · apply (Word.bit _ false).congr
    intro b
    have eq := cell (y b.val) (q b.val) (i b.val) (j b.val)
    rewrite [b.property] at eq
    exact congrArg (Solvable.reply (y b.val).act) eq.symm
  let β := {b // ¬ mover (y b) (i b) (j b) = none}
  let e : β → α := Subtype.val
  let inc : Inclusion Γ (Γ.reindex e) e := ⟨id,fun _ _ => rfl⟩
  let g := fun b : β => (mover (y (e b)) (i (e b)) (j (e b))).get
    (Option.isSome_iff_ne_none.mpr b.property)
  exact hit (h.pull e inc) (l.pull e inc) (fun b => i (e b)) (fun b => j (e b))
    (hi.reindex e) (hj.reindex e) f (fun b => q (e b)) (hl.reindex e) (hr.reindex e)
    g (fun _ => (Option.some_get _).symm)

end

theorem named (y : ChiefJob) (q : y.N.VectorPair) :
    y.N.gens.map (action y).toPerm = y.N.gens.map (grid y q).action.toPerm :=
  congrArg (fun a => y.N.gens.map (RightAction.toPerm a)) (action_eq y q).symm

theorem built (f : FixedVisible) {y : α → ChiefJob}
    (h : ChartData Γ y) (l : Columns Γ y) (q : ∀ b, (y b).N.VectorPair)
    (hl : Word Γ (fun b => (y b).row (q b).source))
    (hr : Word Γ (fun b => (y b).row (q b).target)) :
    Affine.Terminal.Rendered Γ (fun b => (y b).act) (fun b => (y b).N.gens)
      (fun b => grid (y b) (q b)) where
  count := l.count
  labels := Word.congr l.gens fun b =>
    congrArg (Codec.permutation (positions (y b)).length).list.put (named (y b) (q b))
  entry _ e r he i j hi hj :=
    let inc : Inclusion Γ _ e := ⟨r,he⟩
    entry (h.pull e inc) (l.pull e inc) i j hi hj f
      (fun b => q (e b)) (hl.weaken inc) (hr.weaken inc)

theorem renders (labels : LabelsVisible) (f : FixedVisible) : Renders :=
  fun y h q hl hr => built f h (labels y h) q hl hr

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
