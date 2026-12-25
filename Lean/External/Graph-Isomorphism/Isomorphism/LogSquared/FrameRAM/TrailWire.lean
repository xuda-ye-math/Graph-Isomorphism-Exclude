module

public import Isomorphism.LogSquared.FrameRAM.TrailLedger
public import Isomorphism.LogSquared.FrameRAM.PacketSave

@[expose] public section

/-! # A fixed format for recursive questions with no parent stack -/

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
open GI.RAM.Auxiliary.SingleExponential GI.RAM.Auxiliary.SingleExponential.Double
variable {r a : Node} (j : Trail r a) (L : Ledger r)

abbrev flag (x : Fin L.order.length) := ones (bit (L.order.get x ∈ j.omitSet))
def wire := join (series (j.flag L)) (Packet.word a)

theorem wire_length {N : ℕ} (h : Packet.Fits N a) (hd : 0 < a.v.d) (b : L.order.length ≤ N) :
    (j.wire L).length ≤ N^40 := by
  have t : ∀ x, (j.flag L x).length ≤ N^1 := by
    intro x
    simp [flag,bit]
    split <;> have := h.floor <;> omega
  exact Tables.Size.up h.floor (Size.joined h.floor
    (Size.sequence h.floor (j.flag L) (Tables.Size.one b) t) (h.stored hd)) (by decide : _ ≤ 40)

variable {r a : α → Node} {L : ∀ i, Ledger (r i)} {j : ∀ i, Trail (r i) (a i)}

theorem save (u : Indexed Γ L j) (d : Data Γ a)
    (alg : Nonunit.Visible Γ (fun i => (a i).scalarBasis)) :
    Word Γ (fun i => (j i).wire (L i)) := by
  apply join_word _ (Packet.save d alg)
  apply series_word u.entry.count
  let k := fun i => (L i).order.length
  have inc : Inclusion Γ (Γ.bindFin k) Sigma.fst := ⟨some,fun _ _ => rfl⟩
  exact (u.mask inc Sigma.snd (Num.finIndex Γ k)).ones

theorem unpack (v : Base Γ L) (h : Word Γ (fun i => (j i).wire (L i))) :
    Indexed Γ L j ∧ Packet.Read Γ a := by
  unfold wire at h
  obtain ⟨t,w⟩ := read_join h
  refine ⟨⟨v,?_⟩,Packet.read w⟩
  intro β Δ e inc x hx
  exact series_get (f := fun i => (j (e i)).flag (L (e i))) (t.weaken inc) x hx
end Trail

end Node

end GI.LogSquared.FrameRAM
end
