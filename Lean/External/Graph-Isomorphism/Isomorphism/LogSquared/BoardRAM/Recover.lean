module

public import Isomorphism.LogSquared.BoardRAM.Pair

@[expose] public section

/-! # Pull the left projection back to the original cover and repack it -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.ShortBoards
open GI.RAM GI.RAM.First GI.RAM.Formula GI.RAM.First.Image GI.Faithful
open GI.Quartic.OrdinaryRAM.Regular.Rows
open GI.Quartic.OrdinaryRAM.Regular.Rows.RowMarks
open GI.RAM.First.Quartic.LabelScheme (bit_eq_num)

variable {α β : Type} {Γ : Formula.Context α} {Δ : Formula.Context β}
set_option maxRecDepth 2600
set_option maxHeartbeats 650000

open GI.Quartic.Large.Linear.Jobs.ChartRAM
variable {machineTime : ℕ → ℕ} [timing : GI.LogSquared.CoreRAM.Clock machineTime]

open GI.Abelian.Preliminary GI.Service GI.Abelian.Heavy.Compute.Central

open GI.RAM.ShortRead.Pullback
open GI.Quartic.OrdinaryRAM.Regular.Rows.Paired (project)

variable (x : Layer) (U : Numbered x.d x.X.s x.X.Q) (M : x.X.Lift)

abbrev pairGroup (hs : x.sameTop U M = true) :=
  (leftPanel x U M hs).Pairs (rightPanel x)

abbrev readLeft (hs : x.sameTop U M = true) :=
  (thin x).readLeft (x.agree U M hs) (A := Match.side x.q (x.matched M))
    (B := Match.side x.q x.X.r.second) rfl

abbrev recover (hs : x.sameTop U M = true)
    (z : Option (GeneratorCoset (pairGroup x U M hs))) :=
  (thin x).recover (x.X.C.computed.action x.X.C) (x.matched M) x.X.r.second
    x.X.C.view U x.q (x.agree U M hs) rfl z

namespace Read

variable {x : α → Layer} (h : Control Γ x)

include h

variable (U : ∀ i, Numbered (x i).d (x i).X.s (x i).X.Q)
    (hu : ∀ i, (U i).action = (x i).X.top)
include hu

theorem boardCoset (S : ∀ i, GeneratorCoset (x i).X.H)
    (hs : Word Γ (fun i => coset (x i).X.cover (S i))) :
    Word Γ (fun i => coset (boardMap (x i) (U i)) (S i)) := by
  obtain ⟨hl,hr⟩ := parts (fun i => (x i).X.cover) S h.data.degree hs
  have ha := boardList h U hu S hl
  let b := fun i => (⟨[(S i).rep],1⟩ : GeneratorCoset (x i).X.H)
  have hb := boardList h U hu b ((PermList.empty _).cons hr)
  have ht := hb.get (h.data.topDegree.add (h.size.mul (span h)))
    (i := fun _ => ⟨0,by simp [b]⟩) (Num.const Γ 0)
  exact Word.append ha ht

variable (M : ∀ i, (x i).X.Lift) (hM : ∀ i, (x i).X.Computed (M i))
include hM

variable (hs : ∀ i, (x i).sameTop (U i) (M i) = true)

variable (hd : Num Γ (fun i => (x i).d))
    (z : ∀ i, Option (GeneratorCoset (pairGroup (x i) (U i) (M i) (hs i))))
    (hz : Word Γ (fun i => GI.RAM.ShortRead.Pullback.reply (ShortBoards.pair (x i) (U i) (M i) (hs i)).cover (z i)))
include hd hz

theorem readLeft : Word Γ (fun i => GI.RAM.ShortRead.Pullback.reply (Match.board (U i) ((x i).size * (Boards.width (sys (x i)))))
    ((z i).map (GeneratorCoset.project (ShortBoards.readLeft (x i) (U i) (M i) (hs i))))) := by
  have hw := (panels h U hu M hM hs hd).readFirst z hz
  exact project (fun i => Match.board (U i) ((x i).size * (Boards.width (sys (x i)))))
    (fun i => ShortBoards.readLeft (x i) (U i) (M i) (hs i)) _ z (fun _ => rfl) hw

theorem recover :
    Word Γ (fun i => GI.RAM.ShortRead.Pullback.reply (x i).X.cover (ShortBoards.recover (x i) (U i) (M i) (hs i) (z i))) := by
  have hl := h.matched M hM
  have ha := Replies.saturate (fun i => (x i).X.cover) h.data.degree
    (fun i => (x i).X.C.computed.action (x i).X.C) (fun i => (x i).matched (M i)) h.action hl
  have hb := boardCoset h U hu (fun i => (x i).expanded (M i)) ha
  have ht := readLeft h U hu M hM hs hd z hz
  exact Replies.pullAnswer (fun i => (x i).X.cover)
    (fun i => Match.board (U i) ((x i).size * (Boards.width (sys (x i)))))
    (fun i => (x i).X.C.view.faithful) (fun i => Match.board_faithful (U i) _)
    h.data.degree (h.data.topDegree.add (h.size.mul (span h)))
    (fun i => (thin (x i)).image.comp (x i).q) (fun i => (x i).expanded (M i))
    (fun i => (z i).map (GeneratorCoset.project (ShortBoards.readLeft (x i) (U i) (M i) (hs i))))
    ha hb ht

theorem result :
    Word Γ (fun i => GI.RAM.ShortRead.Pullback.reply (x i).X.cover
      ((x i).X.C.packed (ShortBoards.recover (x i) (U i) (M i) (hs i) (z i)))) :=
  h.data.packed _ (recover h U hu M hM hs hd z hz)

end Read

end GI.LogSquared.Wide.Wire.ShortBoards
end
