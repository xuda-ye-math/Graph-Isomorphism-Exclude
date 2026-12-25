module

public import Isomorphism.LogSquared.FrameRAM.StrataFinish

@[expose] public section

/-! # The passive domain carries its own ordered product action -/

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
def serial (n : ℕ) : CoverTable (Fin n) :=
  ⟨List.finRange n,List.mem_finRange,List.nodup_finRange n⟩

theorem serial_rank (n : ℕ) (y : Fin n) : Roster.rank (serial n) y = y.val := by
  have e := Roster.retrieve (serial n) y
  have u := (Roster.position (serial n) y).isLt
  simp only [serial,List.length_finRange] at u
  simp only [serial,List.get_eq_getElem,List.getElem_finRange] at e
  exact congrArg Fin.val e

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

include hd ha sync order in
theorem table (x : ∀ i, S i) (hx : Scan.Table Γ (fun i => (a i).action (u i (x i)))) :
    Scan.Table Γ (fun i => (d i).action (v i (x i))) := by
  let n := fun i => (d i).degree
  have inc : Inclusion Γ (Γ.bindFin n) Sigma.fst := ⟨some,fun _ _ => rfl⟩
  apply Scan.table hd.degree
  apply ((ha.pull inc).passive (fun z => u z.1 (x z.1)) (hx.liftFin n)
    Sigma.snd ((Num.finIndex Γ n).congr fun z => (order z.1 z.2).symm)).congr
  intro z
  rw [order,sync]

end GI.LogSquared.FrameRAM.ListedPair.Strata
end
