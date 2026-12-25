module

public import Isomorphism.First.Quartic.First.Linear.Jobs.ChartRAM.Matching.Pair
public import Isomorphism.First.Quartic.First.Linear.Jobs.ChartRAM.Panels.Return
public import Isomorphism.First.Quartic.First.Linear.Jobs.ChartRAM.Replies
public import GIReduce.Abelian.Preliminary.Quartic.Match.Lift

@[expose] public section

/-!
# Lifting a marked comparison back into its chart

The saturated generators are available in the cover and in the
permutation board. Recover the first component of the comparison,
lift inside this very list, then shorten in the cover. All steps
operate on arbitrary replies, including the absent tag.
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.LogSquared.CoreRAM.Clock machineTime]

namespace GI.Quartic.Large.Linear.Jobs.ChartRAM

open GI.RAM GI.RAM.First GI.RAM.Formula GI.RAM.First.Image GI.Faithful
open GI.Abelian.Preliminary GI.Service GI.Abelian.Heavy.Compute.Central

open GI.RAM.ShortRead.Pullback
open GI.Quartic.OrdinaryRAM.Regular.Rows.Paired (project)

namespace Layer

variable (x : Layer) (U : Numbered x.d x.X.s x.X.Q) (M : x.X.Lift)

abbrev expanded := Cover.saturate (x.X.C.computed.action x.X.C) (x.matched M)
abbrev pairGroup (hs : x.sameTop U M = true) :=
  (x.leftPanel U M hs).Pairs x.rightPanel

abbrev readLeft (hs : x.sameTop U M = true) :=
  x.motion.readLeft (x.agree U M hs) (A := Match.side x.q (x.matched M))
    (B := Match.side x.q x.X.r.second) rfl

abbrev recover (hs : x.sameTop U M = true)
    (z : Option (GeneratorCoset (x.pairGroup U M hs))) :=
  x.motion.recover (x.X.C.computed.action x.X.C) (x.matched M) x.X.r.second
    x.X.C.view U x.q (x.agree U M hs) rfl z

end Layer

namespace Control

variable {α β : Type} {Γ : Context α} {x : α → Layer} (h : Control Γ x)

include h

variable (U : ∀ i, Numbered (x i).d (x i).X.s (x i).X.Q)
    (hu : ∀ i, (U i).action = (x i).X.top)
include hu

theorem boardCoset (S : ∀ i, GeneratorCoset (x i).X.H)
    (hs : Word Γ (fun i => coset (x i).X.cover (S i))) :
    Word Γ (fun i => coset ((x i).boardMap (U i)) (S i)) := by
  obtain ⟨hl,hr⟩ := parts (fun i => (x i).X.cover) S h.data.degree hs
  have ha := h.boardList U hu S hl
  let b := fun i => (⟨[(S i).rep],1⟩ : GeneratorCoset (x i).X.H)
  have hb := h.boardList U hu b ((PermList.empty _).cons hr)
  have ht := hb.get (h.data.topDegree.add (h.size.mul h.width))
    (i := fun _ => ⟨0,by simp [b]⟩) (Num.const Γ 0)
  exact Word.append ha ht

variable (M : ∀ i, (x i).X.Lift) (hM : ∀ i, (x i).X.Computed (M i))
include hM

variable (hs : ∀ i, (x i).sameTop (U i) (M i) = true)

variable (hd : Num Γ (fun i => (x i).d))
    (z : ∀ i, Option (GeneratorCoset ((x i).pairGroup (U i) (M i) (hs i))))
    (hz : Word Γ (fun i => reply ((x i).pair (U i) (M i) (hs i)).cover (z i)))
include hd hz

theorem readLeft : Word Γ (fun i => reply (Match.board (U i) ((x i).size * (x i).width))
    ((z i).map (GeneratorCoset.project ((x i).readLeft (U i) (M i) (hs i))))) := by
  have hw := (h.panels U hu M hM hs hd).readFirst z hz
  exact project (fun i => Match.board (U i) ((x i).size * (x i).width))
    (fun i => (x i).readLeft (U i) (M i) (hs i)) _ z (fun _ => rfl) hw

theorem recover :
    Word Γ (fun i => reply (x i).X.cover ((x i).recover (U i) (M i) (hs i) (z i))) := by
  have hl := h.matched M hM
  have ha := Replies.saturate (fun i => (x i).X.cover) h.data.degree
    (fun i => (x i).X.C.computed.action (x i).X.C) (fun i => (x i).matched (M i)) h.action hl
  have hb := h.boardCoset U hu (fun i => (x i).expanded (M i)) ha
  have ht := h.readLeft U hu M hM hs hd z hz
  exact Replies.pullAnswer (fun i => (x i).X.cover)
    (fun i => Match.board (U i) ((x i).size * (x i).width))
    (fun i => (x i).X.C.view.faithful) (fun i => Match.board_faithful (U i) _)
    h.data.degree (h.data.topDegree.add (h.size.mul h.width))
    (fun i => (x i).motion.image.comp (x i).q) (fun i => (x i).expanded (M i))
    (fun i => (z i).map (GeneratorCoset.project ((x i).readLeft (U i) (M i) (hs i))))
    ha hb ht

theorem result :
    Word Γ (fun i => reply (x i).X.cover
      ((x i).X.C.packed ((x i).recover (U i) (M i) (hs i) (z i)))) :=
  h.data.packed _ (h.recover U hu M hM hs hd z hz)

end Control
end GI.Quartic.Large.Linear.Jobs.ChartRAM

