module

public import GIReduce.Bound.Enumeration.Ordinary.Actions
public import Isomorphism.First.Quartic.First.Linear.Jobs.AttachRAM.Address
public import Isomorphism.First.Quartic.Ordinary.Elementary.Principal.Shorten

@[expose] public section

/-!
# Pulling the chart coset back to the original vector problem

The denominator is a list of independent copies of the hidden kernel.
Its image in the numbered chart is known before the answer arrives.
The pullback uses the original point order, including the deduplication
in the definition of the domain.
-/

noncomputable section

namespace GI.Quartic.Large.Linear.Jobs.Join

open GI.RAM GI.RAM.Formula GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
open GI.Faithful.Ordinary.Frame.Enumeration GI.Tasks
open GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular
open GI.RAM.First GI.RAM.First.Image GI.RAM.ShortRead
open scoped IsMulCommutative GI.Faithful.Layer.Slice

open GI.RAM.First.Affine.Chart

open GI.Abelian.Preliminary GI.Vector.Affine.Frame.Types GI.Abelian.Types
open GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.Principal

namespace Query

variable (q : Query)

def baseView : Atom.View where
  G := q.child.frame.G
  eqG := Classical.typeDecidableEq _
  X := _
  D := q.child.frame.domain
  n := q.n
  e := q.child.frame.number
  order := Atom.View.number_order _ q.child.frame.domain.nodup q.child.frame.domain.covers

theorem base_act : q.baseView.act = q.carrier := rfl

abbrev chartView := Pullback.numbered q.Cover.subtype q.Cover.subtype_injective

abbrev shortened (b : Tables.Answer q.child.frame.G) := (GI.Vector.Affine.Frame.Coordinate.compress q.child.frame b).data

theorem compress_list (l : List q.child.frame.G) :
    compressGenerators (l.map q.carrier) =
      (q.child.frame.domain.reduce l).map q.carrier :=
  GI.RAM.Window.compress_map q.carrier q.child.frame.numberedDomain.faithful
    q.child.frame.domain.member_iff groupMember_spec l

variable (h : q.a.gate)

abbrev pulled (b : q.ChartAnswer) : Tables.Answer q.child.frame.G :=
  b.map (pullCoset q.enter q.child.frame.gens (q.hidden h) q.child.frame.domain (chartDomain q.Cover))

abbrev reply (c : GeneratorCoset q.Top) (b : q.ChartAnswer) :=
  (q.child.problem.syncReply q.a.system q.a.base q.child.pair q.a.relations h.2
    q.a.cells h.1 c b).data

theorem reply_eq (c : GeneratorCoset q.Top) (b : q.ChartAnswer) :
    q.reply h c b = q.shortened (q.pulled h (q.translated h c b)) := rfl

end Query

namespace Data

variable {α : Type} {Γ : Formula.Context α} {x : α → Query} (h : Data Γ x)

include h

theorem shorten (b : ∀ a, Tables.Answer (x a).child.frame.G)
    (hb : Word Γ (fun a => vectorReply (x a).child.frame (b a))) :
    Word Γ (fun a => vectorReply (x a).child.frame ((x a).shortened (b a))) := by
  obtain ⟨hl,hy⟩ := Response.parts (fun a => (x a).carrier) b h.parent.degree hb
  have hd := hl.compressed h.parent.degree
  apply (hb.iteTop ((Word.bit Γ true).append (Word.append hd hy)) (Word.bit Γ false)).congr
  intro i
  dsimp only
  cases b i with
  | none => rfl
  | some z =>
    dsimp only [Option.getD]
    rw [(x i).compress_list]
    rfl

theorem pullChart (valid : ∀ a, (x a).a.gate) (b : ∀ a, (x a).ChartAnswer)
    (hb : Word Γ (fun a => response (x a).Cover.subtype (b a))) :
    Word Γ (fun a => vectorReply (x a).child.frame ((x a).pulled (valid a) (b a))) :=
  Response.pulledVia (fun a => (x a).baseView) (fun a => (x a).chartView)
    (fun a => (x a).child.frame.gens) (fun a => (x a).enter)
    (fun a => (x a).hidden (valid a)) h.parent.degree h.chartDegree
    (fun a => (x a).carrier) (fun a => (x a).Cover.subtype)
    (fun a => (x a).base_act) (fun a => Pullback.numbered_act
      (x a).Cover.subtype (x a).Cover.subtype_injective)
    h.parent.columns.gens h.seed (h.hidden valid) b hb

variable (valid : ∀ a, (x a).a.gate)
    (c : ∀ a, GeneratorCoset (x a).Top)
    (fit : ∀ a, (x a).MatchesCoset (c a))
    (hc : Word Γ (fun a => Pullback.coset (x a).Top.subtype (c a)))

include valid fit hc

theorem reply (b : ∀ a, (x a).ChartAnswer)
    (hb : Word Γ (fun a => response (x a).Cover.subtype (b a))) :
    Word Γ (fun a => vectorReply (x a).child.frame ((x a).reply (valid a) (c a) (b a))) := by
  have ht := h.translated valid c fit hc b hb
  exact h.shorten _ (h.pullChart valid _ ht)

end Data

end GI.Quartic.Large.Linear.Jobs.Join
