module

public import Isomorphism.LogSquared.FrameRAM.PassiveLayout
public import GIReduce.LogSquared.Positions.TreeDualPanelBegin

@[expose] public section

/-! # Locate the passive factors of the next product on the very domain used by the level -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

open DualAxis
namespace PassiveLayout
variable {p r : ℕ} {I : Type} [Fintype I] [DecidableEq I] {T : I → Type}
    [∀ i, Group (T i)] [∀ i, DecidableEq (T i)] (b : ∀ i, Piece (T i) p r)
    (t : ℕ) (hc : Fintype.card I + 1 ≤ 2^(32*r))
    {m : ℕ} [Fact p.Prime] {P V : Type} [Group P]
    (j : Cyclic (ZMod p) (nextGroup b P) m V)
    {O Z : Type} [Fintype O] {B : O → PassiveFactor p r} (D : PassiveData P Z B)
    [Fintype Z] [∀ o, Fintype (B o).G]

local notation "τ" => RightAction.toPerm (GI.Service.Domain.ρ (passiveDomain D))
local notation "inj" => GI.Service.Domain.faithful (passiveDomain D)
local notation "Q" => frameEntry b t hc τ inj j

theorem agrees (x : (perm (Q).q.incl).toPerm.range) :
    block B Z (terminalMap (passiveEntry b t hc τ inj j D) x) = x.val := by
  let e := MulEquiv.ofBijective (τ).rangeRestrict
    ⟨fun _ _ h => (inj) (congrArg Subtype.val h),(τ).rangeRestrict_surjective⟩
  let y := Subgroup.inclusion (frame_range b t hc τ inj j) x
  change block B Z (terminalMap D (e.symm y)) = x.val
  rw [block_order]
  exact congrArg Subtype.val (e.apply_symm_apply y)

def profile (degree : ℕ) : Node.Profile :=
  ⟨p,degree,activeLimits b t,(Q).P,Points (fun o => (B o).G) Z,(perm (Q).q.incl).toPerm.range⟩

variable {W u : ℕ} (hw : currentWidth b B ≤ W) (hu : (childNamed b j).squareCost ≤ u)

include hw hu in
theorem located (degree : ℕ) : (profile b t hc j D degree).Located r W u := by
  let d := initialData b t hc τ inj j D hw hu
  let a : (profile b t hc j D degree).Record r W u :=
    ⟨Z,O,B,d.atlas,d.passive,d.sum,d.score⟩
  exact ⟨a,⟨⟨block B Z,block_injective,agrees b t hc j D⟩⟩⟩

end PassiveLayout

end GI.LogSquared.FrameRAM
end
