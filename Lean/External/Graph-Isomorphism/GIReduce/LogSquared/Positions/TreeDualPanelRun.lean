module

public import GIReduce.LogSquared.Positions.TreeDualPanelBegin

@[expose] public section

/-!
# Execute a full frame and return the corrected reply to the outer query
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Passive
namespace DualAxis
open GI.Vector.Source GI.Linear GI.RadicalFree Subgroup
open GI.Abelian.Heavy.Normalizer
open scoped GI.Linear
open Module GI.LogSquared.Models FrameTree
variable {p r : ℕ} {I : Type} [Fintype I] [DecidableEq I] {T : I → Type}
    [∀ i, Group (T i)] [∀ i, DecidableEq (T i)] (b : ∀ i, Piece (T i) p r)
    (t : ℕ) (hc : Fintype.card I + 1 ≤ 2^(32*r))


open Function
variable {m : ℕ} [Fact p.Prime] {P Y α : Type} [Group P]
    (τ : P →* Equiv.Perm Y) (ht : Injective τ)
    (j : Cyclic (ZMod p) (nextGroup b P) m α)


variable {O Z : Type} [Fintype O] {B : O → PassiveFactor p r} (data : PassiveData P Z B)

local notation "V₀" => frameEntry b t hc τ ht j

variable {W u : ℕ} (hw : currentWidth b B ≤ W) (hu : (childNamed b j).squareCost ≤ u)
    [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z]
    [Fintype (Supported B)] (K : PanelKit p) (hr : highThreshold ≤ r)
    (hs : 64 * Named.orderRate ≤ t) (go : Down p r W (u / 2) Z)

def executeFrame : Execution (V₀) :=
  frameRun K.main
    (frameInputs (u := u) (z := activeLimits b t) K hr hs go B (V₀).envelope)
    (V₀) (V₀).start
    (fun _ => initialData b t hc τ ht j data hw hu)

def readFrame : α :=
  j.restore (executeFrame b t hc τ ht j data hw hu K hr hs go).log.value.result

end DualAxis
end Passive

end Mixed
end GI.LogSquared.Positions
end

