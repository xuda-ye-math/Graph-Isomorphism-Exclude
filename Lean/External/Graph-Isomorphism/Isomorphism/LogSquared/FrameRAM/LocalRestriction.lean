module

public import Isomorphism.LogSquared.FrameRAM.LocalInventory

@[expose] public section

/-! # An inventory survives every deletion, restriction and replay -/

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
open GI.LogSquared.Positions GI.RAM.Auxiliary.SingleExponential
attribute [local instance] Node.restrict Node.tower Node.coeffAlg Node.coeffTower Node.oppTower Node.eqH
open DualAxis GI.Service
variable {r W u : ℕ} {v a : Node} {j : Trail v a}

structure Keeps (j : Trail v a) (t : Inventory v.profile r W u)
    (s : Inventory a.profile r W u) : Prop where
  front : ∀ i, t.front (j.site i) = s.front i
  label : ∀ (g : a.Universe) i, Roster.rank (t.labels (j.site i)) ((j.pad g).1 (j.site i)) =
    Roster.rank (s.labels i) (g.1 i)
  pool : t.pool = s.pool
  back : ∀ (g : a.Universe) (h : g.2 ∈ a.passiveImage),
    ∃ b : (j.pad g).2 ∈ v.passiveImage, t.code ⟨_,b⟩ = s.code ⟨_,h⟩
  cost : t.bitCost = s.bitCost

variable {t : Inventory v.profile r W u} {s : Inventory a.profile r W u}
namespace Keeps
variable (h : Keeps j t s)
include h

theorem narrow (c : GeneratorCoset a.H) :
    ∃ d : Inventory (a.current c).profile r W u, Keeps (j.current c) t d := by
  have i : (a.current c).passiveImage ≤ a.passiveImage := by
    change (perm (a.current c).v.q.incl).toPerm.range ≤ (perm a.v.q.incl).toPerm.range
    rw [perm,perm,RightAction.toPerm_ofPerm,RightAction.toPerm_ofPerm]
    rintro _ ⟨g,rfl⟩
    exact ⟨g.val,rfl⟩
  exact ⟨s.thin i,h.front,h.label,h.pool,fun g e => h.back g (i e),h.cost⟩

theorem replay (z : 0 < a.B.n) :
    ∃ d : Inventory (Packet.replace a z).profile r W u, Keeps (j.replay z) t d := by
  exact ⟨s,h.front,h.label,h.pool,h.back,h.cost⟩

theorem residual (c : GeneratorCoset a.H) (K : Subgroup (a.ambient c)) (y : Seeds K) :
    ∃ d : Inventory (a.tailNode c K y).profile r W u, Keeps (j.residual c K y) t d := by
  have i : (a.tailNode c K y).passiveImage ≤ a.passiveImage := by
    change (perm (a.tailNode c K y).v.q.incl).toPerm.range ≤ (perm a.v.q.incl).toPerm.range
    rw [perm,perm,RightAction.toPerm_ofPerm,RightAction.toPerm_ofPerm]
    rintro _ ⟨g,rfl⟩
    exact ⟨a.embed c K g,rfl⟩
  exact ⟨s.thin i,h.front,h.label,h.pool,fun g e => h.back g (i e),h.cost⟩

end Keeps
end Local

end Node

end GI.LogSquared.FrameRAM
end
