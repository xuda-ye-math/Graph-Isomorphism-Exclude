module

public import Isomorphism.LogSquared.FrameRAM.StrataMatch

@[expose] public section

/-! # Uniform intersection on two successive products of local groups -/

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
open GI.RAM.QuarticProjection GI.RAM.First.Quartic.Inflation
open GI.LogSquared.Wide.Wire.CoordinatePlay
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
variable [∀ i j, Fintype (T i j)] [∀ i j, DecidableEq (T i j)]
    [∀ i j, Fintype (U i j)] [∀ i j, DecidableEq (U i j)]
    (hu : ∀ i, Function.Injective (u i))

include ha hd hu sync order
set_option maxHeartbeats 500000 in
theorem answer (p : ∀ i, Coupling.Pair (S i))
    (hl : Word Γ (fun i => Pullback.coset ((a i).action.comp (u i)) (p i).left))
    (hr : Word Γ (fun i => Pullback.coset ((a i).action.comp (u i)) (p i).right)) :
    Word Γ (fun i => Solvable.reply ((a i).action.comp (u i))
      (solve (d i) (a i) (u i) (v i) (hu i) (sync i) (p i)).answer) :=
  Cyclic.project (fun i => (a i).action.comp (u i)) (fun i => (a i).faithful.comp (hu i))
    (fun _ => groupMember) (fun _ => groupMember_spec)
    (fun i => both (d i) (a i) (u i) (v i) (p i)) ha.degree
    (encoded (a := a) (d := d) hd ha u v sync order hu p hl hr)

set_option maxHeartbeats 500000 in
theorem service : PrefixRead.Service Γ (fun i => (a i).action.comp (u i))
    (fun i => solve (d i) (a i) (u i) (v i) (hu i) (sync i)) := by
  refine ⟨ha.degree,fun i => (a i).faithful.comp (hu i),?_⟩
  intro β Δ e inc
  exact answer (S := fun i => S (e i)) (I := fun i => I (e i)) (J := fun i => J (e i))
    (T := fun i => T (e i)) (U := fun i => U (e i))
    (a := fun i => a (e i)) (d := fun i => d (e i)) (hd.pull inc) (ha.pull inc)
    (fun i => u (e i)) (fun i => v (e i))
    (fun i => sync (e i)) (fun i => order (e i)) (fun i => hu (e i))

end GI.LogSquared.FrameRAM.ListedPair.Strata
end
