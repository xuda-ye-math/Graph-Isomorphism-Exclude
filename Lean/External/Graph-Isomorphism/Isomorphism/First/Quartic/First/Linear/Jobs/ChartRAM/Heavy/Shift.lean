module

public import Isomorphism.First.Quartic.First.Linear.Jobs.ChartRAM.Heavy.Transport
public import Isomorphism.First.Quartic.First.Linear.Jobs.ChartRAM.Heavy.Rank

@[expose] public section

/-!
# Active and padded board letters

An active letter is decoded into a factor and its local letter, then
transported and ranked again. The unused suffix of the common width
is copied unchanged.
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.LogSquared.CoreRAM.Clock machineTime]

namespace GI.Quartic.Large.Linear.Jobs.ChartRAM.Heavy

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image
open GI.RAM.First.Quartic.Inflation GI.RAM.First.Quartic.Inflation.Affine.Height
open GI.Quartic.OrdinaryRAM.Regular.Rows
open GI.Service GI.Abelian.Heavy.Compute.Central GI.Faithful


open GI.RAM.First.Quartic.LabelScheme (bit_eq_num)

namespace PassData

variable {α β : Type} {Γ : Formula.Context α} {v : α → Atom.View}
    {F D : ∀ i, BoardAt (v i)} {m : α → ℕ}
    {u : ∀ i, Board.Pass (F i) (D i)} {g : ∀ i, Perm (v i).n}
    (h : PassData Γ v F D u g m)


include h

theorem shift (k : ∀ i, Fin (F i).points.length) (hk : Num Γ (fun i => (k i).val)) :
    Num Γ (fun i => ((D i).rank ((u i).shift ((F i).rank.symm (k i)))).val) := by
  let a := fun i => ((F i).rank.symm (k i)).1
  let b := fun i => ((F i).rank.symm (k i)).2
  obtain ⟨ha,hb⟩ := h.src.read k hk
  exact h.dst.rank (fun i => (u i).shift ((F i).rank.symm (k i))) (h.move a ha)
    (h.letter a ha b hb)

theorem stretch {w : α → ℕ} (hw : ∀ i, (D i).points.length ≤ w i)
    (k : ∀ i, Fin (w i)) (hk : Num Γ (fun i => (k i).val)) :
    Num Γ (fun i => ((u i).stretch (hw i) (k i)).val) := by
  let P := fun i => (k i).val < (F i).points.length
  have hp : Num Γ (fun i => bit (P i)) := by
    apply (bit_not (bit_eq_num (h.src.length.sub hk) (Num.const _ 0))).congr
    intro i
    simp only [P,Nat.sub_eq_zero_iff_le,not_le]
  refine cases_word hp ?_ ?_
  · let e := @Subtype.val α P
    have hx := (h.reindex e).shift (fun z => ⟨(k z.1).val,z.2⟩) (hk.reindex e)
    apply Word.congr hx.ones
    intro z
    dsimp only
    rw [Board.Pass.stretch,dite_eq_left z.property]
    rfl
  let e := @Subtype.val α (fun i => ¬ P i)
  apply Word.congr (hk.reindex e).ones
  intro z
  dsimp only
  rw [Board.Pass.stretch,dite_eq_right z.property]
  rfl

end PassData
end GI.Quartic.Large.Linear.Jobs.ChartRAM.Heavy

