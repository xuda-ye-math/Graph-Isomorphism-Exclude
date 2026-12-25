module

public import Isomorphism.LogSquared.FrameRAM.PassiveArrival
public import Isomorphism.LogSquared.FrameRAM.PassiveSeeds

@[expose] public section

/-! # Inherit the original one-point base through restriction, deletion and changes of product -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

namespace Node
open DualAxis GI.LogSquared.Positions
variable {v : Node} {r W u : ℕ}

namespace Profile
def Single (s : Profile) (r W u : ℕ) :=
  ∃ a : s.Record r W u, Nonempty (Layout a) ∧ Nonempty a.Z ∧ Subsingleton a.Z

variable {s t : Profile}

theorem Single.located (h : s.Single r W u) : s.Located r W u := by
  obtain ⟨a,e,_⟩ := h
  exact ⟨a,e⟩

theorem Restricts.single (e : s.Restricts t) (h : s.Single r W u) : t.Single r W u := by
  obtain ⟨a,⟨p⟩,z,w⟩ := h
  obtain ⟨J,hJ,rfl⟩ := e
  exact ⟨a.thin hJ,⟨p.thin hJ⟩,z,w⟩

theorem Deletes.single (e : s.Deletes t) (h : s.Single r W u) : t.Single r W u := by
  obtain ⟨a,⟨p⟩,z,w⟩ := h
  obtain ⟨B,J,hJ,rfl⟩ := e
  exact ⟨a.erase B hJ,⟨p.erase hJ B⟩,z,w⟩

end Profile

end Node

open DualAxis
namespace PassiveLayout
variable {p r s W w u d : ℕ} [Fact p.Prime] {Z V : Type} [Fintype Z]
    (l : Level p r w u Z V (levelLimit r w * d)) (hr : highThreshold ≤ r)
    (hs : s ≤ 2^r) (hW : W ≤ s*r) (hw : w ≤ W)
    [DecidableEq l.I] [∀ i, DecidableEq (l.T i)] [∀ o, Fintype (l.B o).G]
    (i : l.round.index)

theorem arrival_single [Nonempty Z] [Subsingleton Z] (degree : ℕ) :
    (destination l hr hs hW hw i degree).Single r W u := by
  let U := passiveDomain l.data
  let d := initialData l.pieces DualAxis.threshold (l.slots_bound hr hs hW hw i)
    U.ρ.toPerm U.faithful (l.round.task i) l.data ((l.valid i).2.2.1.trans hw)
    (l.valid i).2.2.2.1
  let a : (destination l hr hs hW hw i degree).Record r W u :=
    ⟨Z,l.O,l.B,d.atlas,d.passive,d.sum,d.score⟩
  exact ⟨a,⟨⟨block l.B Z,block_injective,agrees l.pieces DualAxis.threshold
    (l.slots_bound hr hs hW hw i) (l.round.task i) l.data⟩⟩,
    inferInstanceAs (Nonempty Z),inferInstanceAs (Subsingleton Z)⟩

end PassiveLayout

end GI.LogSquared.FrameRAM
end
