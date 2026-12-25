module

public import Isomorphism.LogSquared.LocalRAM.RankDeposit

@[expose] public section

/-! # Issuing a child only on the nonempty common branch -/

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

namespace Run
variable {r : ℕ} (x : Run r)

abbrev targetChild (q : x.Arrival) := x.child q.ready q.value

abbrev recover (q : x.Arrival) (b : (x.targetChild q).j.Reply) :=
  x.restore q.ready (x.merged q.ready q.value b)

def returns : Option x.Arrival → Bits → Script → Prop
  | none,w,s => s = [] ∧ w = [false]
  | some q,w,s => ∃ b, Exit.Matches (x.targetChild q) b s ∧
      w = QuarticJoined.reply x.target (x.recover q b)

end Run

variable {α : Type} {Γ : Formula.Context α} {r : ℕ} {x : α → Run r}
    {δ : Type} {Λ : Context δ} {y : δ → Wire.Job} {e : α → δ}
    (hy : Wire.Job.Reads Λ y) (inc : Inclusion Λ Γ e)
    (hd : ∀ i, (x i).y.d = (y (e i)).d) (p : Ports Γ x)
include hy inc hd p

set_option maxHeartbeats 650000 in
theorem child (q : ∀ i, (x i).Arrival)
    (w : Word Γ (fun i => (x i).safe (some (q i))))
    (s : α → Script) (b : ∀ i, ((x i).targetChild (q i)).j.Reply)
    (hb : ∀ i, Exit.Matches ((x i).targetChild (q i)) (b i) (s i)) :
    Plays Γ s (fun i => QuarticJoined.reply (x i).target ((x i).recover (q i) (b i))) := by
  let l := fun i => (q i).ready
  let z := fun i => (q i).value
  have raw : Word Γ (fun i => Driver.frame ((x i).wire.ready (l i)) ++
      QuarticJoined.present (l i).packet.C.host (z i)) :=
    (w.drop (Num.const Γ 1)).congr fun _ => by
      simp only [Run.safe,List.drop_succ_cons,List.drop_zero]
      rfl
  obtain ⟨hl,hz⟩ := Fields.split raw
  have basis := p.visible.longBasis p.main p.scale
  have hw := question (x := x) l hl basis z hz p
  have step := Exit.run hy inc (fun i => (x i).targetChild (q i)) hd
    p.visible.screen.data.measure
    ((hw.drop p.visible.screen.data.measure.put.length).congr fun i => List.drop_left) b s hb
  refine step.finish ?_
  intro β f resp
  let X := fun i => x (f i)
  have out := merged (x := X) (fun i => l (f i)) (hl.reindex f)
    (basis.reindex f) (fun i => z (f i)) (hz.reindex f) (p.reindex f) (fun i => b (f i)) resp
  exact restore (x := X) (fun i => l (f i)) (hl.reindex f) (basis.reindex f)
    (fun i => (X i).merged (l (f i)) (z (f i)) (b (f i))) out

end Rank

end GI.LogSquared.Wide.Wire.Sweep
end
