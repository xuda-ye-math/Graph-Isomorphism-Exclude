module

public import Isomorphism.LogSquared.FrameRAM.LocalDetectDeck
public import Isomorphism.LogSquared.FrameRAM.SummandSlotMatrix

@[expose] public section

/-! # The natural model selected on the displayed simple table -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

namespace Node
open GI.RAM.First.Quartic.LabelScheme
open scoped _root_.Classical
open GI.LogSquared.Models GI.LogSquared.Wide.Wire.CoordinatePlay.PrefixRead
open GI.RAM.ShortRead GI.LogSquared.Positions
namespace Local
open GI.LogSquared.Wide.Wire GI.Service DualAxis

structure Choice where
  p : ℕ
  deck : MatchPlay.Deck
  pick : Models.Answer deck.rows.length
  hit : Models.scan deck.rows = some pick
  correct : Models.Ready deck.all pick
  prime : pick.1.val.p = p

namespace Choice
variable (u : Choice)

abbrev width := u.pick.1.val.m * Nat.clog 2 (u.pick.1.val.p ^ u.pick.1.val.a)

def model : NaturalCover u.deck.G u.p u.width :=
  let M := u.correct.readCover
  { M with characteristic := u.prime ▸ M.characteristic }

abbrev right := u.model.cover.elements
abbrev vectors := u.model.vectors

theorem result : MatchPlay.resultRows u.deck = u.right.rows.map u.model.cover.project := by
  rw [MatchPlay.resultRows,u.hit]
  exact MatchPlay.trialList_eq u.deck u.pick u.correct

theorem matrix : MatchPlay.scanMatrix u.deck = MatchPlay.coverTest u.model := by
  rw [MatchPlay.scanMatrix,u.hit]
  exact (MatchPlay.cover_test u.correct).symm

end Choice

def Space.choice (q : Space) {p r : ℕ} (k : Detect.Recognized q.G p r) (j : k.val.I) :
    Choice :=
  let d := q.simple k.val j
  let h := @k.property j d.dec d.table
  ⟨p,MatchPlay.Deck.full d,h.choose,h.choose_spec.1,h.choose_spec.2.1,h.choose_spec.2.2⟩
end Local

end Node

end GI.LogSquared.FrameRAM
end
