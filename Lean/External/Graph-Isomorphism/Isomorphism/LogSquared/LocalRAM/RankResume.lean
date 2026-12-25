module

public import Isomorphism.LogSquared.LocalRAM.RankChild

@[expose] public section

/-! # Checking the tag before attempting to read an arrival -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.Sweep

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.First.Quartic.Inflation
open GI.RAM.Quartic GI.RAM.Quartic.Focus GI.Faithful GI.Faithful.Linked GI.Faithful.Ordinary
open GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.LogSquared.Feedback GI.LogSquared.Wide.Focused

open Bilateral
open GI.Quartic.OrdinaryRAM.Regular.Layers renaming Input → StageInput
open GI.RAM.Quartic.Aligned.Common
open GI.Faithful.Ordinary.Frame GI.Faithful.Ordinary.Frame.Mixed
open GI.Quartic.OrdinaryRAM.Regular
open GI.Height GI.Height.Alignment
open GI.RAM.ShortRead
open GI.RAM.Quartic.Aligned.Common
open GI.Faithful.Linked.Presented.Side

namespace Rank

variable {α : Type} {Γ : Formula.Context α} {r : ℕ} {x : α → Run r}
    {δ : Type} {Λ : Context δ} {y : δ → Wire.Job} {e : α → δ}
    (hy : Wire.Job.Reads Λ y) (inc : Inclusion Λ Γ e)
    (hd : ∀ i, (x i).y.d = (y (e i)).d) (p : Ports Γ x)
include hy inc hd p

theorem resume (t : ∀ i, Option (x i).Arrival) (w : Word Γ (fun i => (x i).safe (t i)))
    (s : α → Script) (out : α → Bits)
    (h : ∀ i, (x i).returns (t i) (out i) (s i)) : Plays Γ s out := by
  have test : Num Γ (fun i => bit ((t i) = none)) :=
    Word.congr (w.iteTop (Num.const Γ 0).ones (Num.const Γ 1).ones)
      (fun i => (x i).stop _)
  apply Plays.option test
  · intro β f hf
    have empty (i : β) : s (f i) = [] ∧ out (f i) = [false] := by
      have hv := h (f i)
      rw [hf i] at hv
      exact hv
    exact (Plays.done (Word.bit _ false)).congr (fun i => (empty i).1.symm)
      (fun i => (empty i).2.symm)
  intro β f q hq
  have live (i : β) : ∃ b, Exit.Matches ((x (f i)).targetChild (q i)) b (s (f i)) ∧
      out (f i) = QuarticJoined.reply (x (f i)).target ((x (f i)).recover (q i) b) := by
    have hv := h (f i)
    rw [hq i] at hv
    exact hv
  choose b hb eq using live
  have hw := (w.reindex f).congr fun i => congrArg (x (f i)).safe (hq i)
  exact (child hy (Pass.restrict inc f) (fun i => hd (f i)) (p.reindex f)
    q hw (fun i => s (f i)) b hb).congr (fun _ => rfl) (fun i => (eq i).symm)

theorem replay (s : α → Script) (out : α → Bits)
    (h : ∀ i, (x i).returns (x i).arrived (out i) (s i)) :
    Plays Γ (fun i => (x i).script ++ s i) out :=
  (deposit p).bind (r := s) (fun f w => resume hy (Pass.restrict inc f)
    (fun i => hd (f i)) (p.reindex f) (fun i => (x (f i)).arrived) w (fun i => s (f i)) (fun i => out (f i)) (fun i => h (f i)))

end Rank

end GI.LogSquared.Wide.Wire.Sweep
end
