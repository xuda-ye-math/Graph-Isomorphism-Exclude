module

public import Isomorphism.SingleExponential.Chief.Render.Tails
public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Terminal.Order.Enumeration.Merge

@[expose] public section

/-!
# Computing all shifted subgroup comparisons in one indexed pass
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Terminal.SingleExponential

open Formula Image GI.Faithful GI.Vector.Affine GI.RAM.Quartic

variable {α : Type} {Γ : Context α} {d : α → ℕ} {z : ∀ i, Point (d i)}
    [∀ i, Nontrivial (z i).M.V] (w : Shown Γ z)
    (r : ∀ i, (z i).Row) (hr : Num Γ (fun i => (r i).val))

-- No row traversal here inspects the recognition search.
attribute [local irreducible] Frame.Chief.letterCount

set_option maxHeartbeats 500000 in
include w hr in
theorem Shown.lineWord {aux : GI.RAM.Auxiliary.SingleExponential.Solver}
    (branch : BranchVisible aux)
    (hs : PermList Γ (fun i => ((z i).tails (r i)).map ((z i).rowAct (r i)))) :
    Word Γ (fun i => Solvable.reply ((z i).restoreTask (r i) aux).act
      ((z i).restoreTask (r i) aux).reply) := by
  have m := mergeShifted (G := fun i => ((z i).atom (r i)).group)
    (n := fun i => (z i).m) (fun i => (z i).rowAct (r i))
    (fun i => (z i).view.faithful.comp ((z i).atom (r i)).group.subtype_injective)
    (fun i => ((z i).atom (r i)).gens) (fun i => ((z i).atom (r i)).generated)
    (fun i => ((z i).atom (r i)).shortDisplay.K) (fun i => (z i).tails (r i))
    (fun i g => ((z i).branch (r i) aux g).answer) w.data.degree hs (fun {β} {Δ} e a he g hg =>
      branch (Γ := Δ) (d := fun j => d (e j)) (z := fun j => z (e j))
        (w.pull (Δ := Δ) e a he) (fun j => r (e j)) (hr.pull (Δ := Δ) e a he) g hg)
  exact m.congr fun i => congrArg (Solvable.reply ((z i).rowAct (r i)))
    ((z i).merged (r i) aux).symm

end GI.RAM.First.Quartic.Inflation.Affine.Terminal.SingleExponential
