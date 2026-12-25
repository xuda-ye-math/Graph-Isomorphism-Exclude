module

public import Isomorphism.LogSquared.CoordinateRAM.PointPairOrder

@[expose] public section

/-! # Identify the pairing read from each natural cover -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.MatchPlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open GI.RAM.Quartic
open GI.LogSquared.Models

variable {α : Type} {Γ : Formula.Context α}

open GI.LogSquared.Wide.Wire.ModelPlay
variable {a : α → Deck} {j : ∀ i, Trial (a i).rows.length}

def coverPair {T : Type} [Group T] {p w : ℕ} (D : NaturalCover T p w) :=
  zeroAt D.vectors.rows

theorem cover_pair {T : Type} [Group T] [DecidableEq T] {l : List T} {h : ∀ y, y ∈ l}
    {b : Answer l.length} (z : Models.Ready h b) :
    coverPair z.readCover = trialPair b.1 b.2 := by
  rcases b with ⟨v,t⟩
  let u := Format.ofTrial v
  let _ : Fintype u.K := Fintype.ofList u.table.rows u.table.all
  cases t with
  | sl => exact zero_order u.table (Equiv.refl (Fin v.val.m))
  | sp => exact zero_order u.table (pairEquiv (v.val.m/2))
  | su => exact zero_order u.table (Equiv.refl (Fin v.val.m))
  | quad A => exact zero_order u.table (Equiv.refl (Fin v.val.m))

end GI.LogSquared.Wide.Wire.MatchPlay
end
