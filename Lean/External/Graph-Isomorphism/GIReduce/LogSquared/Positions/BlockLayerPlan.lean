module

public import GIReduce.LogSquared.Positions.BlockLayerData

@[expose] public section

/-!
# A presented layer runs the two comparison algorithms on their original request types
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Blocks
namespace Sections
open Module Discrepancy FrameTree.Levels Coupling
variable {A k G : Type} [Ring A] [Field k] [Algebra k A] [Group G]

namespace Presentation
variable {p : Layer A k G} {b : ℕ} (t : Presentation p b)

abbrev Job := Key t.D t.s (t.M.profile k) t.l ⊕ Cover.Job k G p.band p.left

abbrev Answer : t.Job → Type :=
  Phases.Answer (SiteReply t.D t.s (t.M.profile k) t.l t.π t.τ t.ρ t.x t.y t.sites)
    (Cover.Reply (k := k) (G := G) (B := p.band) (X := p.left))

def dim : t.Job → ℕ := Sum.elim
  (keySize t.D t.s (t.M.profile k) t.l k) Cover.loadDim

variable [Finite G] (meet : ∀ q : Pair G, q.Reply)

def plan : Query t.Answer (Stack.Reply p.labels) :=
  letI := t.eqG
  oneLayer t.D t.s k t.M t.l t.π t.τ t.ρ t.x t.y t.allH t.allI t.shape t.kernel
    t.generates t.section_ok meet t.domain t.sites p.action p.stable p.aligned p.aligned'
    p.cyclic p.killed t.encoding

theorem price (service : ∀ q, t.Answer q) :
    let ds := ((t.plan meet).requests service).map t.dim
    squares ds ≤ (b+4)*p.width^2 ∧ ∀ n ∈ ds, n ≤ p.room := by
  let _ := t.eqG
  exact actual_price t.D t.s k t.M t.l t.π t.τ t.ρ t.x t.y t.allH t.allI t.shape t.kernel
    t.generates t.section_ok meet t.domain t.sites p.action p.stable p.aligned p.aligned'
    p.cyclic p.killed t.encoding service t.periods t.nodup t.embeds t.coord

end Presentation

end Sections

end Blocks

end Mixed
end GI.LogSquared.Positions
end

