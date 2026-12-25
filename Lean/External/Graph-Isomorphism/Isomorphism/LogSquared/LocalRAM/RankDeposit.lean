module

public import Isomorphism.LogSquared.LocalRAM.RankMerge

@[expose] public section

/-! # The ready packet and the surviving common coset suffice for the last call -/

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

structure Arrival (x : Run r) where
  ready : x.Ready
  value : GeneratorCoset ready.packet.C.group

def accepted : Option x.Ready → Option x.Arrival
  | none => none
  | some l => (x.localValue l).map (fun z => ⟨l,z⟩)

abbrev arrived := x.accepted x.settled

def safe : Option x.Arrival → Bits
  | none => [false]
  | some q => true :: (Driver.frame (x.wire.ready q.ready) ++
      QuarticJoined.present q.ready.packet.C.host q.value)

theorem stop (a : Option x.Arrival) :
    (if (x.safe a).headD false then ones 0 else ones 1) = ones (bit (a = none)) := by
  cases a with
  | none => rw [bit_true rfl]; rfl
  | some q => rw [bit_false (by simp)]; rfl

end Run

def collect (w : Bits) :=
  let u := w.drop 1
  let y := Fields.skip u
  let z := Driver.frame (Fields.first u) ++ y.drop 1
  if w.headD false then
    if y.headD false then true :: z else [false]
  else [false]

theorem collect_eq {r : ℕ} (x : Run r) (t : Option x.Ready) :
    collect (x.receipt t) = x.safe (x.accepted t) := by
  cases t with
  | none => rfl
  | some l =>
    simp only [Run.receipt,Run.accepted]
    cases x.localValue l <;>
      simp only [collect,List.singleton_append,List.drop_succ_cons,List.drop_zero,
        Fields.first_frame,Fields.skip_frame] <;> rfl

variable {α : Type} {Γ : Formula.Context α} {r : ℕ} {x : α → Run r}

theorem collect_word {v : α → Bits} (hv : Word Γ v) :
    Word Γ (fun i => collect (v i)) := by
  let one := Num.const Γ 1
  have a := hv.drop one
  have y := Fields.skip_word a
  have z := (Fields.frame_word (Fields.first_word a)).append (y.drop one)
  exact hv.iteTop (y.iteTop ((Word.bit Γ true).append z) (Word.bit Γ false)) (Word.bit Γ false)

theorem deposit (ports : Ports Γ x) :
    Plays Γ (fun i => (x i).script) (fun i => (x i).safe (x i).arrived) :=
  (script (x := x) ports (ports.visible.longBasis ports.main ports.scale)).finish fun e hv =>
    (collect_word hv).congr fun i => collect_eq (x (e i)) (x (e i)).settled

end Rank

end GI.LogSquared.Wide.Wire.Sweep
end
