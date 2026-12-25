module

public import Isomorphism.LogSquared.FrameRAM.StrataAddress
public import Isomorphism.LogSquared.FrameRAM.CascadeDualManual
public import Isomorphism.LogSquared.FrameRAM.PacketPlayback

@[expose] public section

/-! # A complete replacement page independent of the choice of a basis for the lifts -/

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
open GI.RAM.QuarticProjection GI.RAM.First.Quartic.Inflation
open GI.LogSquared.Wide.Wire.CoordinatePlay
open GI.RAM.Quartic
open Node.Local Node.Local.Tape GI.RAM.Auxiliary.SingleExponential.Double
open Cascade Cascade.Dual GI.LogSquared.Positions DualAxis FrameTree FrameTree.Levels
open GI.Service
attribute [local instance] Node.restrict Node.tower Node.coeffAlg Node.coeffTower Node.oppTower Node.eqH

def Stacked.replay (b : Stacked) (h : 0 < b.panel.B.n) : Stacked where
  p := b.p
  J := b.J
  U := b.U
  back := b.back
  z := b.z
  job := (Packet.replace b.panel h).v
  bases := (Packet.replace b.panel h).B
  front := b.front
  sorted := b.sorted
  compatible := b.compatible

structure Archive where
  shape : Stacked
  letters : Letters shape.panel shape.front.sites
  rate : Rate
  N : ℕ
  inventory : Inventory shape.panel.profile rate.r rate.W rate.u
  active : ∀ j, inventory.labels j = shape.front.labels j
  passive : ∀ g : shape.panel.passiveImage, ∃ y : Full shape.U Unit,
    g.val = shape.back.action y ∧ inventory.code g = addresses shape.back y
  price : inventory.bitCost = rate.passive
  logOrder : ∀ i, shape.job.P.u i = Nat.clog 2 (Nat.card (shape.job.P.T i))
  cutoff : shape.z.t = threshold
  pos : 0 < shape.job.d
  slots : shape.front.sites.rows.length ≤ N
  bounded : Packet.Fits N shape.panel

namespace Archive
variable (b : Archive)

abbrev original := b.shape.panel
abbrev layout := b.shape.replay (Packet.fits_native b.original b.pos)
abbrev node := b.layout.panel

def ledger : Trail.Ledger b.node where
  order := b.shape.front.sites.rows
  nd := b.shape.front.sites.unique
  ys := b.shape.front.tail.rows
  model := b.layout.model
  room := b.layout.room
  D := (show Letters b.node b.shape.front.sites from ⟨b.letters.vec,b.letters.dual⟩).book

def root : Root := ⟨b.node,b.ledger,b.N,b.slots,fun _ => True⟩

def activeDeck (i : Fin b.shape.front.sites.rows.length) :=
  b.inventory.front (b.shape.front.sites.rows.get i)

def chart : Bits :=
  join (join (join (ones b.N) (ones b.shape.p))
    (join (ones b.shape.z.M) (ones (2^b.shape.z.M))))
    (join (join (keys b.shape.back) (Numbered.marks b.original b.shape.front b.letters))
      (join (join (bundle b.activeDeck) (bundle b.inventory.pool.get))
        (Packet.word b.original)))

def page : Page := ⟨b.root,b.rate,b.chart⟩

theorem same : b.node.solutions = b.original.solutions :=
  Packet.preserves b.original (Packet.fits_native b.original b.pos)

theorem initial {F : Page → Prop} (h : F b.page) : Page.admits F b.page.initial :=
  b.page.initialValid h ⟨b.bounded.floor,b.bounded.labels,b.bounded.prime,
    b.bounded.height,b.bounded.coeff⟩ trivial b.pos
end Archive

end GI.LogSquared.FrameRAM.ListedPair.Strata
end
