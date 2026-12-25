module

public import GIReduce.Bound.LogSquared.Active.Packet
public import GIReduce.Bound.Ordinary.Nonprincipal.Automaton

@[expose] public section

/-!
# Reading the top and restricting to selected rows on the marked domain
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Active
open GI.Bound GI.Faithful GI.Faithful.Ordinary GI.Tasks
open GI.Faithful.Ordinary.Frame GI.Faithful.Ordinary.Frame.Mixed
open Track
open scoped IsMulCommutative GI.Faithful.Layer.Slice
universe i
variable {d w u a b k m e work calls : ℕ} {j g : Internal d} {c : Rules}
    {R : Frame j} {F : Frame g} {hd : 5 ≤ d} {y : Track.Ticket R e}
    {X : Tariff.Auxiliary.{i}} (go : Respond R e X c w u (Sum.inl y))
    (q : Affine.Raw.Item F hd)

open GI.Abelian.Types GI.Height GI.Faithful.Ordinary.Elementary
attribute [local instance] Task.finiteImage
variable (ha : ¬ q.task.topOnly F)
    (hi : q.Inside (F.partSlice (some false)) F.leftover) (main : GI.CFSG)

open GI.Abelian.Preliminary GI.Vector.Affine GI.FiniteAlgebra GI.FiniteAlgebra.Transport
variable (z : q.task.leaf.job.Seed)
    (hn : ¬ Principal q.task.leaf.frame.action q.task.leaf.job.f)
    (r : Mark q z)

def readTop : Cover q z r →* (q.task.top F).range :=
  ChartAnswer.readTop (q.task.orbitRows F z).outer (shortMap q z r)
    (Affine.Marker.top _ _ _ _ _ (q.task.top F).range.subtype_injective)
    (z.orbitGenerators (q.task.gamma F) (q.task.orbitProjection F))
    (z.orbitGenerators_eq (q.task.gamma F) (q.task.orbitProjection F))
    (q.task.top F).range.subtype (q.task.top F).range.subtype_injective

theorem read_eq :
    readTop q z r = (q.task.orbitStructure F z hn).top.comp (interpret q z hn r) :=
  ChartAnswer.top_comp (q.task.orbitRows F z).outer (shortMap q z r) _ _ _ _ _
    (q.task.orbitStructure F z hn).denote _ (q.task.orbitStructure F z hn).top rfl

def keep := Masking.restrict (q.task.orbitRows F z).separately (shortMap q z r)
  (List.finRange _) (asMembers (q.task.Γ F) (q.task.gamma F) rfl)

theorem keeps : Clips (interpret q z hn r) (q.task.orbitStructure F z hn).top
    (q.task.orbitStructure F z hn).product (keep q z r) :=
  (q.task.orbitStructure F z hn).clips (asMembers (q.task.Γ F) (q.task.gamma F) rfl)
    (shortMap q z r) (List.finRange _)
    (Affine.Marker.kernel _ _ _ _ _ (q.task.top F).range.subtype_injective
      q.task.leaf.simple hn).le List.mem_finRange (asMembers_generated _ _ _)


end GI.LogSquared.Wide.Active
end
