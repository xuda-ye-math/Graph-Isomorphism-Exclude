module

public import Isomorphism.LogSquared.CoordinateRAM.PointMatrixFamilies

@[expose] public section

/-! # Pass the fixed-vector predicate through the natural cover and its vector order -/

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


def coverTest {T : Type} [Group T] {p w : ℕ} (D : NaturalCover T p w) :=
  ranked D.cover.elements.rows (fun g => (D.cover.matrix g).val) D.vectors.rows

set_option maxHeartbeats 600000 in
theorem cover_test {T : Type} [Group T] [DecidableEq T] {l : List T} {h : ∀ y, y ∈ l}
    {b : Answer l.length} (z : Models.Ready h b) :
    coverTest z.readCover = trialTest b.1 b.2 := by
  rcases b with ⟨v,t⟩
  let u := Format.ofTrial v
  let _ : Fintype u.K := Fintype.ofList u.table.rows u.table.all
  cases t with
  | sl =>
    exact ranked_order u.table (Equiv.refl (Fin v.val.m))
      (sl u v.val.m).rows (specialMap u v.val.m).matrix
  | sp =>
    exact ranked_order u.table (pairEquiv (v.val.m/2))
      (sp u (v.val.m/2)).rows (fun g => g.val.val)
  | su =>
    let q := v.val.p^(v.val.a/2)
    exact ranked_order u.table (Equiv.refl (Fin v.val.m))
      (su u v.val.m q).rows (unitaryMap u v.val.m q).matrix
  | quad A =>
    exact ranked_order u.table (Equiv.refl (Fin v.val.m))
      (omegaGroup u A).rows (omegaMap u A).matrix

end GI.LogSquared.Wide.Wire.MatchPlay
end
