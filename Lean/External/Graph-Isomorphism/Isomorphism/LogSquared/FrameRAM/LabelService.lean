module

public import Isomorphism.LogSquared.FrameRAM.LabelTail

@[expose] public section

/-! # A uniform coset-intersection service for subgroups of the product -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM.ListedPair

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.ShortRead
open GI.Faithful GI.FiniteAlgebra.Transport GI.Position GI.Position.Batches
open scoped _root_.Classical

open GI.LogSquared.Models GI.RAM.First.Affine.Chart
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.RAM.First.Quartic.LabelScheme GI.LogSquared.Wide.Wire.CoordinatePlay.PrefixRead
open Node
variable {α : Type} {Γ : Formula.Context α}
    {I S Y : α → Type} {T : ∀ i, I i → Type} [∀ i, Group (S i)]
    [∀ i j, Group (T i j)] [∀ i j, Fintype (T i j)] [∀ i j, DecidableEq (T i j)]
    {d : ∀ i, RegularOrder (T i) (Y i)} (h : RegularOrder.Read Γ d)
    (u : ∀ i, S i →* Full (T i) (Y i))

open GI.RAM.QuarticProjection GI.RAM.First.Quartic.Inflation
open GI.LogSquared.Wide.Wire.CoordinatePlay

include h
omit [∀ i j, Fintype (T i j)] [∀ i j, DecidableEq (T i j)] in
theorem observe : Tail.Observe Γ (fun i => (d i).action.comp (u i))
    (fun i => back (d i) (u i)) := by
  refine ⟨h.degree,h.back,?_⟩
  intro β Δ e inc x hx
  let k := fun i => (d (e i)).tail.rows.length
  have ext : Inclusion Δ (Δ.bindFin k) Sigma.fst := ⟨some,fun _ _ => rfl⟩
  apply Scan.table (h.back.weaken inc)
  exact ((h.pull inc).pull ext).passive (fun z => u (e z.1) (x z.1)) (hx.liftFin k)
    (fun z => (d (e z.1)).tail.rows.get z.2)
    ((Num.finIndex Δ k).congr fun z => (Roster.rank_at _ z.2).symm)

variable (hu : ∀ i, Function.Injective (u i))
    (hs : ∀ i, Group.IsSolvable (back (d i) (u i)).range)

theorem answer (p : ∀ i, Coupling.Pair (S i))
    (hl : Word Γ (fun i => Pullback.coset ((d i).action.comp (u i)) (p i).left))
    (hr : Word Γ (fun i => Pullback.coset ((d i).action.comp (u i)) (p i).right)) :
    Word Γ (fun i => Solvable.reply ((d i).action.comp (u i))
      (response (d i) (u i) (hu i) (hs i) (p i)).answer) := by
  let v := fun i => (d i).action.comp (u i)
  have hv : ∀ i, Function.Injective (v i) := fun i => (d i).faithful.comp (hu i)
  let a := fun i => listed (d i).sites (label (u i)) (p i)
  let z := fun i => paired (v i) (hv i) (d i).sites (label (u i)) (back (d i) (u i))
    (hs i) (p i)
  let val := fun i => Pullback.reply (Wreath.square (v i))
  let Δ := Γ.adjoin fun i => val i (a i)
  let Ω := Δ.adjoin fun i => val i (z i)
  have left : Inclusion Γ Δ id := ⟨some,fun _ _ => rfl⟩
  have both : Inclusion Γ Ω id := ⟨some ∘ some,fun _ _ => rfl⟩
  apply (encoded h u hu p hl hr).letWord
  apply (Tail.run ((observe h u).pull left) hv hs a (Word.input Δ none)).letWord
  exact Cyclic.project v hv (fun _ => groupMember) (fun _ => groupMember_spec) z
    (h.degree.weaken both) (Word.input Ω none)

theorem service : PrefixRead.Service Γ (fun i => (d i).action.comp (u i))
    (fun i => response (d i) (u i) (hu i) (hs i)) := by
  refine ⟨h.degree,fun i => (d i).faithful.comp (hu i),?_⟩
  intro β Δ e inc
  exact answer (h.pull inc) (fun i => u (e i)) (fun i => hu (e i)) (fun i => hs (e i))

end GI.LogSquared.FrameRAM.ListedPair
end
