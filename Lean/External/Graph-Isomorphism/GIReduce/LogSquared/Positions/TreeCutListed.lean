module

public import GIReduce.LogSquared.Positions.TreeCutProbe

@[expose] public section

/-!
# A transversal scan when the affine action factors through a single coordinate
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Cut
open Module GI.FiniteAlgebra GI.FiniteAlgebra.Transport
open GI.Service GI.Vector.Affine GI.Vector.Affine.Search
open scoped commutatorElement
variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {N : GI.Vector.Affine.Frame.{0,0} p P d} (x : Job N)
    (hs : N.action.Simple) (hn : ¬ Principal N.action x.f)
    (A : Node N.G (Fintype.card P))

omit [DecidableEq P] in
theorem closed_fibre : TernaryClosed x.solutions := by
  intro g h k hg hh hk
  have e := (N.action.cocycle_fiber x.f x.cocycle h g).mpr (Eq.trans hg (Eq.symm hh))
  change x.f (g*h⁻¹*k) = x.target
  rw [x.cocycle,e,map_zero,zero_add]
  exact hk

def scanBranch (hz : Silent N.action x.f A.group) (r : N.G) :
    Dispatch.Result {g : A.group | g.val*r ∈ x.solutions} 0 1 := by
  letI := N.coords.decEq
  have he (g : A.group) : g.val*r ∈ x.solutions ↔ x.f r = x.target := by
    change x.f (g.val*r) = x.target ↔ _
    rw [x.cocycle,hz.2 _ g.property,map_zero,zero_add]
  by_cases hit : x.f r = x.target
  · refine Dispatch.Result.leaf (some ⟨asMembers A.group A.gens A.generated,1⟩) ?_
    ext g
    change g * 1⁻¹ ∈ listGroup (asMembers A.group A.gens A.generated) ↔ g.val*r ∈ x.solutions
    rw [asMembers_generated]
    exact iff_of_true (Subgroup.mem_top _) ((he g).mpr hit)
  · refine Dispatch.Result.leaf none ?_
    ext g
    exact iff_of_false id (hit ∘ (he g).mp)

def scan (hz : Silent N.action x.f A.group) (m : ℕ) (hm : A.group.index ≤ m) :
    Dispatch.Result x.solutions 0 m := by
  let rs := transversals N.gens m N.π N.points N.faithful N.full A.gens
  have h := transversals_spec N.gens m N.π N.points N.faithful N.full A.gens N.generated
    (by rwa [A.generated])
  have cover : Covers A.group rs := A.generated ▸ h.2
  exact (Dispatch.Result.gather A.group (scanBranch x A hz) rs cover (closed_fibre x)).relax
    (by rw [mul_one]; exact h.1)

def coordinateReply (u : Probe N.G) (hz : Silent N.action x.f (kernelNode N u).group) :
    x.Reply :=
  let r := scan x (kernelNode N u) hz u.cap (by rw [kernel_group]; exact u.small)
  x.finish r.answer r.correct

end Cut

end Mixed
end GI.LogSquared.Positions
end

