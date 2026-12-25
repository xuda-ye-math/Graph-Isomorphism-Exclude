module

public import Isomorphism.LogSquared.CoordinateRAM.PointPrefixMeet

@[expose] public section

/-! # Bound the state after each nonempty prefix of intersections -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.RAM.ShortRead GI.RAM.QuarticProjection
open GI.Position.Batches.Coupling GI.Tables.Subset
open GI.RAM.First.Quartic.Inflation.Affine.Mixed.Local

namespace PrefixRead

variable {T : α → Type} [∀ i, Group (T i)] {n : α → ℕ}
    {U : ∀ i, T i →* Perm (n i)} {F : ∀ i, ∀ p : Pair (T i), p.Reply}

open GI.Position.Batches
section Chain
variable {H : Type} [Group H] (f : ∀ q : Pair H, q.Reply)
  (a b : Tables.Subset.Result H) (l : List (Tables.Subset.Result H))

theorem snoc :
    (Coupling.combine a (l ++ [b])).run f = (meet ((Coupling.combine a l).run f) b).run f := by
  induction l generalizing a with
  | nil => rw [List.nil_append,Coupling.combine,Coupling.combine,Query.run_bind]; rfl
  | cons x l ih =>
    rw [List.cons_append,Coupling.combine,Query.run_bind,Coupling.combine,Query.run_bind,ih]

theorem advance (j : Fin l.length) :
    (Coupling.combine a (l.take (j.val+1))).run f =
      (meet ((Coupling.combine a (l.take j.val)).run f) (l.get j)).run f := by
  rw [List.take_succ_eq_append_getElem j.isLt,snoc]
  rfl

theorem small {m : ℕ} (v : H →* Perm m) (hv : Function.Injective v)
    (j : ℕ) (hj : j ≤ l.length) :
    (Solvable.reply v ((Coupling.combine a (l.take j)).run f)).length ≤
      (Solvable.reply v a).length + replyWidth m := by
  cases j with
  | zero => exact Nat.le_add_right _ _
  | succ j =>
    let k : Fin l.length := ⟨j,hj⟩
    rw [advance f a l k]
    let _ : Finite H := Finite.of_injective v hv
    exact (short_size v hv _ (meet_short f _ _) le_rfl).trans (Nat.le_add_left _ _)

end Chain

end PrefixRead

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
