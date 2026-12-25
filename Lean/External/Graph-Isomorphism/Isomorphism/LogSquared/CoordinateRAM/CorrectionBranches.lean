module

public import Isomorphism.LogSquared.CoordinateRAM.CorrectionCompute

@[expose] public section

/-!
# Restoring the exact reply in all three branches of the position test
-/

noncomputable section
set_option autoImplicit false

namespace GI.RAM.First.Quartic.Inflation.Affine.Correction

open Formula Image GI.Faithful GI.Vector.Affine GI.RAM.Quartic
open GI.Vector.Affine.Frame.Coordinate GI.FiniteAlgebra.Transport Module
open GI.LogSquared.Coordinates

namespace Task

variable (z : Task)

theorem absent (h : z.reply = none) : z.answer = none := by
  unfold answer LineCorrection.restore
  split
  · rfl
  · rename_i b _ hb _
    exact (Option.some_ne_none b (hb.symm.trans h)).elim

theorem zero (h : z.left = 0) : z.answer = z.reply := by
  unfold answer LineCorrection.restore
  split
  · rename_i hz _
    exact hz.symm
  · rename_i hz _
    rw [dite_eq_left ((pivot_none _ _).mpr h)]
    exact hz.symm

def hit (hp : z.reply ≠ none) (hn : z.left ≠ 0) : z.Hit where
  coset := z.reply.get (Option.isSome_iff_ne_none.mpr hp)
  exact := by
    have h := z.valid
    have e : some (z.reply.get (Option.isSome_iff_ne_none.mpr hp)) = z.reply := Option.some_get _
    rw [← e] at h
    exact h
  nonzero := hn

theorem exactHit (b : z.Hit) (hb : z.reply = some b.coset) :
    z.answer = (LineCorrection.exactHit z.ρ z.e z.Y z.B z.left z.right b).answer := by
  unfold answer LineCorrection.restore
  split
  · rename_i h _
    exact (Option.some_ne_none _ (hb.symm.trans h)).elim
  · rename_i c _ hc _
    have e := Option.some.inj (hc.symm.trans hb)
    subst c
    rw [dite_eq_right (mt (pivot_none _ _).mp b.nonzero)]

end Task

namespace Visible

variable {α : Type} {Γ : Context α} {z : α → Task}
    {r : ∀ i, (z i).Reading}
variable (h : Visible Γ z r)
include h

variable (hw : Word Γ (fun i => Solvable.reply (z i).act (z i).reply))
include hw

theorem present (hp : ∀ i, (z i).reply ≠ none) (hn : ∀ i, (z i).left ≠ 0) :
    Word Γ (fun i => Solvable.reply (z i).act (z i).answer) := by
  let b := fun i => (z i).hit (hp i) (hn i)
  have he (i) : (z i).reply = some (b i).coset := (Option.some_get _).symm
  have hr : Word Γ (fun i => Solvable.reply (z i).act (some (b i).coset)) :=
    hw.congr (fun i => congrArg (Solvable.reply _) (he i))
  obtain ⟨hl,hg⟩ := Solvable.parts (fun i => (z i).act) (fun i => some (b i).coset) h.degree hr
  have t : Presented Γ z r b := ⟨h,hl,hg⟩
  exact t.result.congr (fun i => congrArg (Solvable.reply _) ((z i).exactHit _ (he i)).symm)

theorem nonzero (hn : ∀ i, (z i).left ≠ 0) :
    Word Γ (fun i => Solvable.reply (z i).act (z i).answer) := by
  refine cases_word (Solvable.absent (fun i => (z i).act) (fun i => (z i).reply) hw) ?_ ?_
  · apply (Word.bit _ false).congr
    intro i
    rw [(z i.val).absent i.property]
    rfl
  let e := @Subtype.val α (fun i => (z i).reply ≠ none)
  exact (h.reindex e).present (hw.reindex e) (fun i => i.property) (fun i => hn (e i))

theorem restore : Word Γ (fun i => Solvable.reply (z i).act (z i).answer) := by
  refine cases_word h.vanishes ?_ ?_
  · apply (hw.reindex Subtype.val).congr
    intro i
    exact congrArg (Solvable.reply _) ((z i.val).zero i.property).symm
  let e := @Subtype.val α (fun i => (z i).left ≠ 0)
  exact (h.reindex e).nonzero (hw.reindex e) (fun i => i.property)

end Visible
end GI.RAM.First.Quartic.Inflation.Affine.Correction
