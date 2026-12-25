module

public import Isomorphism.LogSquared.FrameRAM.StrataBack

@[expose] public section

/-! # Reading the second diagonal from the ambient permutation -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM.ListedPair.Strata

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.ShortRead
open GI.Faithful GI.FiniteAlgebra.Transport GI.Position GI.Position.Batches
open scoped _root_.Classical

open GI.LogSquared.Models GI.RAM.First.Affine.Chart
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.RAM.First.Quartic.LabelScheme GI.LogSquared.Wide.Wire.CoordinatePlay.PrefixRead
open Node
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
variable {α : Type} {Γ : Formula.Context α}
    {I J S : α → Type} {T : ∀ i, I i → Type} {U : ∀ i, J i → Type}
    [∀ i, Group (S i)] [∀ i j, Group (T i j)] [∀ i j, Group (U i j)]
    {d : ∀ i, RegularOrder (U i) Unit}
    {a : ∀ i, RegularOrder (T i) (Fin (d i).degree)}
    (hd : RegularOrder.Read Γ d) (ha : RegularOrder.Read Γ a)
    (u : ∀ i, S i →* Full (T i) (Fin (d i).degree))
    (v : ∀ i, S i →* Full (U i) Unit)
    (sync : ∀ i x, (u i x).2 = (d i).action (v i x))
    (order : ∀ i y, Roster.rank (a i).tail y = y.val)

include hd ha sync order
theorem passive_matches (j : ∀ i, J i) (hj : Num Γ (fun i => Roster.rank (d i).sites (j i))) :
    Seed.Matches Γ (fun i => test (label (v i) (j i))) (fun _ => 1)
      (fun i => (a i).action.comp (u i)) := by
  intro β Δ e r hr x y hx hy
  have inc : Inclusion Γ Δ e := ⟨r,hr⟩
  have get := table (S := fun i => S (e i)) (I := fun i => I (e i)) (J := fun i => J (e i))
    (T := fun i => T (e i)) (U := fun i => U (e i))
    (a := fun i => a (e i)) (d := fun i => d (e i)) (hd.pull inc) (ha.pull inc) (fun i => u (e i))
    (fun i => v (e i)) (fun i => sync (e i)) (fun i => order (e i))
  exact ListedPair.label_matches hd v j hj (e := e) Δ r hr x y (get x hx) (get y hy)

variable [∀ i j, Fintype (T i j)] [∀ i j, DecidableEq (T i j)]
    [∀ i j, Fintype (U i j)] [∀ i j, DecidableEq (U i j)]
    (hu : ∀ i, Function.Injective (u i))

include hu in
set_option maxHeartbeats 550000 in
theorem encoded (p : ∀ i, Coupling.Pair (S i))
    (hl : Word Γ (fun i => Pullback.coset ((a i).action.comp (u i)) (p i).left))
    (hr : Word Γ (fun i => Pullback.coset ((a i).action.comp (u i)) (p i).right)) :
    Word Γ (fun i => Pullback.reply (Wreath.square ((a i).action.comp (u i)))
      (both (d i) (a i) (u i) (v i) (p i))) := by
  apply walk (S := S) (I := J) (T := U) (fun i => (a i).action.comp (u i)) (fun i => (a i).faithful.comp (hu i))
    (fun i => (d i).sites) (fun i => label (v i))
    (fun i => ListedPair.listed (a i).sites (label (u i)) (p i)) ha.degree hd.count _
    (ListedPair.encoded ha u hu p hl hr)
  intro β Δ e inc j hj
  refine ⟨(hd.size inc j hj).congr ?_,?_⟩
  · intro i
    exact (Fintype.card_fin _).symm.trans
      (Fintype.card_congr (RegularOrder.number _).symm)
  exact passive_matches (S := fun i => S (e i)) (I := fun i => I (e i)) (J := fun i => J (e i))
    (T := fun i => T (e i)) (U := fun i => U (e i))
    (a := fun i => a (e i)) (d := fun i => d (e i)) (hd.pull inc) (ha.pull inc) (fun i => u (e i)) (fun i => v (e i))
    (fun i => sync (e i)) (fun i => order (e i)) (fun i => (d (e i)).sites.rows.get (j i))
    (hj.congr fun i => (Roster.rank_at _ (j i)).symm)

end GI.LogSquared.FrameRAM.ListedPair.Strata
end
