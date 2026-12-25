module

public import Isomorphism.LogSquared.FrameRAM.TrailStart
public import Isomorphism.LogSquared.FrameRAM.TrailEdge

@[expose] public section

/-! # The original enumeration and its filtered descendants -/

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
open GI.LogSquared.Positions GI.Service
attribute [local instance] Node.restrict Node.tower Node.coeffAlg Node.coeffTower Node.oppTower Node.eqH

namespace Trail
structure Ledger (r : Node) where
  order : List r.v.P.I
  nd : order.Nodup
  ys : List r.Y
  model : r.Model
  room : Model.Room model
  D : r.Book order

variable {r a : Node} (j : Trail r a) (L : Ledger r)

def Ledger.sites : CoverTable r.v.P.I where
  rows := L.order
  all x := List.mem_iff_get.mpr ⟨L.D.pos x,L.D.index x⟩
  unique := L.nd

abbrev slots := Subtable.table j.site L.sites j.site.injective
abbrev rows := (j.slots L).rows
abbrev old (k : Fin (j.rows L).length) := Roster.position L.sites (j.site ((j.rows L).get k))

theorem index (k : Fin (j.rows L).length) :
    L.order.get (j.old L k) = j.site ((j.rows L).get k) :=
  Roster.retrieve L.sites _

def book : a.Book (j.rows L) where
  vec := Subtable.table j.vec L.D.vec j.vec.injective
  dual := Subtable.table j.dual L.D.dual j.dual.injective
  pos := Roster.position (j.slots L)
  index := Roster.retrieve (j.slots L)

abbrev larger (y : a.axes.Frame) : r.axes.Frame :=
  (y.1.map j.vec,y.2.map j.dual)

variable {r a : α → Node} {L : ∀ i, Ledger (r i)} {j : ∀ i, Trail (r i) (a i)}

structure Base (Γ : Formula.Context α) {r : α → Node} (L : ∀ i, Ledger (r i)) : Prop where
  entry : Entry Γ r (fun i => (L i).order)
  points : PointsRead Γ r (fun i => (L i).ys)
  cuts : Model.Cuts Γ (fun i => (L i).model) (fun i => (L i).order)
  ready : Model.Ready Γ (fun i => (L i).room)
  read : Book.Read Γ (fun i => (L i).D)

structure Indexed (Γ : Formula.Context α) {r a : α → Node} (L : ∀ i, Ledger (r i))
    (j : ∀ i, Trail (r i) (a i)) : Prop extends Base Γ L where
  mask : Mask Γ r (fun i => (L i).order) (fun i => (j i).omitSet)

theorem Base.pull (u : Base Γ L) {β : Type} {Δ : Formula.Context β} {e : β → α}
    (inc : Inclusion Γ Δ e) : Base Δ (r := r ∘ e) (fun i => L (e i)) :=
  ⟨u.entry.pull inc,u.points.pull inc,Model.Cuts.pull (a := r) (p := fun i => (L i).model)
      (l := fun i => (L i).order) u.cuts inc,Model.Ready.pull (a := r) (p := fun i => (L i).model)
      (R := fun i => (L i).room) u.ready inc,u.read.pull inc⟩

theorem Indexed.pull (u : Indexed Γ L j) {β : Type} {Δ : Formula.Context β} {e : β → α}
    (inc : Inclusion Γ Δ e) :
    Indexed Δ (r := r ∘ e) (a := a ∘ e) (fun i => L (e i)) (fun i => j (e i)) := by
  refine ⟨u.toBase.pull inc,?_⟩
  intro γ Ω f k
  exact u.mask (e := e ∘ f) ⟨k.port ∘ inc.port,fun t z =>
    (k.value (inc.port t) z).trans (inc.value t (f z))⟩
end Trail

end Node

end GI.LogSquared.FrameRAM
end
