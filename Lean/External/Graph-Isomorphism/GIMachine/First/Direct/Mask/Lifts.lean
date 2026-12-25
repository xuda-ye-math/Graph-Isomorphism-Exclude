module

public import GIMachine.First.Direct.Frame
public import GIMachine.First.Affine.Chart.Letters.Action
public import GIMachine.First.Affine.Chart.Letters.Pairs

@[expose] public section

/-!
# Interpreting the recovered cycles in the ambient section

The lifts are read in the faithful domain inherited from the ambient
group. Their projections contain every three-cycle in the recognized
natural action, with no choice of new representatives.
-/

noncomputable section

namespace GI.RAM.First.Direct.Mask

open Formula GI.Tables GI.Tables.Fixed.Joint

section

variable {H : Type} [Group H] {d s a : ℕ} {u : Section d s H} (w : u.Seed)
    (hd : 5 ≤ d) (bound : Simple.ExceptionalOrder.{0} d a)
    (hl : ¬ w.order ≤ (Scales.mk d).P ^ Simple.sparseExponent a 0)

theorem ambient (g : w.K) :
    (frame w hd bound hl).act g = u.base.action g.val.val := by
  change u.permutation.toPerm g.val = _
  rw [Section.permutation, RightAction.toPerm_ofPerm]
  rfl

theorem cover (t : w.T) (ht : ((frame w hd bound hl).z.recognize t).val.IsThreeCycle) :
    t ∈ (frame w hd bound hl).cycles.map (u.project.subgroupMap w.K) := by
  let F := frame w hd bound hl
  have inList := (F.three t).mpr ht
  rw [← F.cycles_map] at inList
  exact inList

end

variable {α : Type} {Γ : Context α} {d s : α → ℕ} {a : ℕ}
    {H : α → Type} [∀ i, Group (H i)] {u : ∀ i, Section (d i) (s i) (H i)}
    (w : ∀ i, (u i).Seed) (hd : ∀ i, 5 ≤ d i)
    (bound : ∀ i, Simple.ExceptionalOrder.{0} (d i) a)
    (hl : ∀ i, ¬ (w i).order ≤ (Scales.mk (d i)).P ^ Simple.sparseExponent a 0)

theorem lifts
    (ready : Affine.Chart.Letters.Ready Γ (fun i => frame (w i) (hd i) (bound i) (hl i))) :
    let l : ∀ i, List (w i).K := fun i => (frame (w i) (hd i) (bound i) (hl i)).cycles
    Scan.Table (Γ.bindFin fun i => (l i).length)
      (fun z => (u z.1).base.action ((l z.1).get z.2).val.val) := by
  apply Word.congr ready.cycle
  intro z
  exact congrArg (Codec.permutation (s z.1)).put
    (ambient (w z.1) (hd z.1) (bound z.1) (hl z.1) _)

end GI.RAM.First.Direct.Mask
