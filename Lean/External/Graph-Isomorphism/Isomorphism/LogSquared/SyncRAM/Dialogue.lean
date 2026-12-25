module

public import Isomorphism.LogSquared.SyncRAM.Callbacks

@[expose] public section

/-! # Combine the successful projection with the paired and central checks -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.Payload.Joint
open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.Bound GI.Tasks GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
open GI.Quartic.OrdinaryRAM.Regular.Layers GI.LogSquared.Feedback
open GI.Quartic.Large.Linear
open GI.LogSquared.Wide.Focused Track VectorEntry.Carrier
open scoped IsMulCommutative GI.Faithful.Layer.Slice
variable {α β : Type} {Γ : Formula.Context α} {Δ : Formula.Context β}
variable {e : ℕ}
set_option maxRecDepth 3200
set_option maxHeartbeats 850000

open GI.Abelian.Preliminary GI.Abelian.Preliminary.Cover GI.Service GI.Height
open GI.Faithful.Ordinary.Frame.Mixed
open GI.RAM.ShortRead.Pullback
open VectorEntry
open Jobs.ChartRAM
open GI.Quartic.OrdinaryRAM.Regular.Layers renaming Input → StageInput

namespace Choice
variable {h : Host e} {main : GI.CFSG} (u : Choice h main)

abbrev next (p : Option u.Pair) : u.Program :=
  Split.next u.x.C.residual u.x.B u.x.H.subtype u.x.H.subtype_injective p

end Choice

open ShortBoards
variable {machineTime : ℕ → ℕ} [timing : GI.LogSquared.CoreRAM.Clock machineTime]

variable {main : GI.CFSG} {x : α → Host e} {u : ∀ i, Choice (x i) main}

namespace Running
variable (h : Running Γ u)
include h


variable (s : ∀ i, (u i).Schedule)

theorem finish (z : ∀ i, Option (u i).Pair)
    (hz : Word Γ (fun i => GI.RAM.ShortRead.Pullback.reply (u i).double.square (z i))) :
    Plays Γ (fun i => (s i).log (GI.Abelian.Preliminary.close (z i)))
      (fun i => (u i).output (GI.Abelian.Preliminary.close (z i))) := by
  apply Replies.switch (fun i => (u i).double.square) z hz
    (fun i p => (s i).log (GI.Abelian.Preliminary.close p))
    (fun i p => (u i).output (GI.Abelian.Preliminary.close p))
    (fun _ => ⟨rfl,rfl⟩)
  intro β e p hp
  have hh := h.reindex e
  have hc := hh.centers (fun i => s (e i)) p hp
  refine Plays.congr (Plays.finish hc ?_) (fun _ => (List.append_nil _).symm) (fun _ => rfl)
  intro γ f recv
  exact Replies.exit (fun i => (u (e (f i))).x.H.subtype)
    (hh.reindex f).given.data.degree (fun i => (u (e (f i))).value (.centers (p (f i)))) recv

theorem ordinaryStep (p : ∀ i, (u i).Pair)
    (hp : Word Γ (fun i => coset (u i).double.square (p i))) :
    Plays Γ (fun i => (s i).log ((u i).next (some (p i))))
      (fun i => (u i).output ((u i).next (some (p i)))) := by
  let z := fun i => (u i).double.diagonal (p i)
  have hq := h.ordinary s z (h.doubled.diagonalLeft p) (h.doubled.diagonalRight p hp)
  let a := fun i => (u i).value (.ordinary (z i))
  let b := fun i => (u i).double.filter (p i) (a i)
  apply Plays.bind hq (r := fun i => (s i).log (GI.Abelian.Preliminary.close (b i)))
  intro β e recv
  have hh := h.reindex e
  have hf := hh.doubled.filter (fun i => p (e i)) (hp.reindex e) (fun i => a (e i)) recv
  exact hh.finish (fun i => s (e i)) (fun i => b (e i)) hf

theorem afterMatch (a : ∀ i, (u i).Result)
    (ha : Word Γ (fun i => GI.RAM.ShortRead.Pullback.reply (u i).x.H.subtype (a i))) :
    Plays Γ (fun i => (s i).log ((u i).next ((u i).double.matched (a i))))
      (fun i => (u i).output ((u i).next ((u i).double.matched (a i)))) := by
  apply Replies.switch (fun i => (u i).double.square)
    (fun i => (u i).double.matched (a i)) (h.doubled.matched a ha)
    (fun i p => (s i).log ((u i).next p))
    (fun i p => (u i).output ((u i).next p)) (fun _ => ⟨rfl,rfl⟩)
  intro β e p hp
  exact (h.reindex e).ordinaryStep (fun i => s (e i)) p hp

theorem play : Plays Γ (fun i => (s i).script)
    (fun i => (u i).output (u i).transcript) := by
  let r := fun i => (u i).value (.matching (u i).beginTest)
  let q := fun i => (u i).next ((u i).double.matched (r i))
  apply Plays.bind (h.matching s) (r := fun i => (s i).log (q i))
  intro β e recv
  exact (h.reindex e).afterMatch (fun i => s (e i)) (fun i => r (e i)) recv


theorem run : Plays Γ (fun i => (s i).script) (fun i => (u i).response) := by
  apply Plays.finish (h.play s)
  intro β f recv
  exact (h.given.reindex f).packed (fun i => (u (f i)).raw (u (f i)).transcript) recv

end Running

end GI.LogSquared.Wide.Wire.Payload.Joint
end
