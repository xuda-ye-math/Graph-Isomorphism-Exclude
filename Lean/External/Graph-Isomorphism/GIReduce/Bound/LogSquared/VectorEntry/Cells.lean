module

public import GITheory.FPT.Classification
public import GITheory.FPT.Local
public import GIReduce.Vector.Homogeneous.Quartic.Split.Entry
public import GIReduce.Vector.Homogeneous.Quartic.Split.Script
public import GIReduce.Vector.Homogeneous.Quartic.Enlarged.Entry

public import GIReduce.Bound.LogSquared.VectorEntry.Children

@[expose] public section

/-!
# A single recursive visit for each nonzero ordered cell
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.VectorEntry
open GI.Bound GI.Tasks GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
open GI.Vector.Homogeneous GI.FiniteAlgebra.Transport
open Track
universe i
variable {d e p u w v l t work calls : ℕ} {j : Internal d} {R : Frame j} {c : Rules}
    {X : Tariff.Auxiliary.{i}} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {N : GI.Vector.Affine.Frame.{0,0} p P d}

variable {I : Type} [Fintype I] [DecidableEq I]
open GI.Faithful.Ordinary.Frame.Quartic
def postprocess {z : (Track.family R e X).Node} (go : Track.Respond R e X c l t z)
    {α β : Type} {good : α → Prop} {test : β → Prop} {mass : ℕ}
    (port : (Track.family R e X).Port z α good mass) (lift : α → β)
    (ok : ∀ a, good a → test (lift a)) :
    Wide.Fragment go β test True mass 0 0 0 where
  body := (go port.child).bind (fun y => .done (lift (cast port.result y)))
  visits _ := [port.child]
  valid f _ hf hr := by
    simp only [Query.run_bind,Query.run]
    unfold Checks at hf
    simp only [Query.requests_bind,Query.requests,List.append_nil] at hf
    exact ok _ (port.sound _ (hr _ List.mem_cons_self hf))
  localCost _ _ := by
    simp only [Query.localCost_bind,Query.localCost,List.map_cons,List.map_nil,List.sum_cons,
      List.sum_nil,add_zero,zero_add,le_refl]
  requests _ _ := by
    simp only [Query.requests_bind,Query.requests,List.append_nil,List.map_cons,List.map_nil,
      List.sum_cons,List.sum_nil,add_zero,zero_add,le_refl]
  fourth f h := (Wide.direct go port True 0 0 0).fourth f h

def cellFragment (inc : (vectors R e).Inclusion X)
    (models : GI.CFSG.Factors) (est : Height.OuterBudget.EstimatesAt GI.CFSG.Scale.floor)
    (A : Relative N u w v) (S : Split.System A.linear A.top.ker I)
    (hn : N.Bounds (size j e)) (src : GI.Vector.Source.Sourced N.action (size j e))
    (path : Track.Reaches R e A.profile)
    (localMass : A.profile.mass ≤ 2 * R.maxLog)
    (z : (Track.family R e X).Node) (go : Track.Respond R e X c l t z)
    (hl : (Track.family R e X).label z = A.profile.label)
    (y : N.VectorPair) (many : 2 ≤ Fintype.card I) (a b : I) :
    Wide.Fragment go N.Clipped (Script.Good A S y (.inl (a,b))) True
      (A.child S a).profile.mass 0 0 0 := by
  let F := A.blockFrame S a
  let x : F.V := A.left S a y
  let w' : F.V := A.right S a b y
  let _ := F.coords.decEq
  by_cases h : x = 0 ∨ w' = 0
  · exact Wide.Fragment.terminal go (.done (A.cell S a b (Transport.zeroPair F x w')))
      (fun _ _ _ => A.cell_exact S a b y _ (Transport.zero_exact x w' h))
      (fun _ _ => le_rfl) (fun _ _ => le_rfl)
  let pair : F.VectorPair := ⟨x,w',fun hx => h (.inl hx),fun hw => h (.inr hw)⟩
  have step := A.child_edge S a models est (e := Track.weight d e) many
  let port := vectorPort inc z F (A.child S a) (A.blockFrame_bounds S a hn)
    (A.block_sourced S a src) (A.child_roots S a hn) (path.extend step) (A.child_local S a localMass) pair (by rw [hl]; exact step.step)
  refine postprocess go port (fun r => A.cell S a b (F.clip r)) ?_
  intro r hr
  apply A.cell_exact
  rw [GI.Vector.Affine.Frame.clip_eq r hr.2]
  exact hr.1

end GI.LogSquared.Wide.VectorEntry
end
