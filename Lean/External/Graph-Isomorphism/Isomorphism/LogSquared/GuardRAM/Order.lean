module

public import GIReduce.Bound.LogSquared.VectorEntry.Ordered
public import Isomorphism.LogSquared.GuardRAM.SplitLeaves
public import GIReduce.Bound.LogSquared.Synchronized.History

@[expose] public section

/-! # Gated calls in the ordered split trace -/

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
namespace Ordered
open Script
variable (A : Relative N u w v) (S : Split.System A.linear A.top.ker I) (base : I)
    (y : N.VectorPair) {z : (Track.family R e X).Node} (go : Track.Respond R e X c l t z)
    (row : ∀ a b, Wide.Fragment go N.Clipped (Good A S y (.inl (a,b))) True
      (A.child S a).profile.mass 0 0 0)

variable (last : ∀ r h, (Track.family R e X).Port z N.Raw
    (gated A S base y r (.inr h)) (A.attachmentFull S base).mass)
    (probe : Wide.Fragment go (A.Relations S base) (Relative.Relations.Good A S base)
      True (A.child S base).profile.mass 0 0 0)
    (many : 2 ≤ Fintype.card I) (hl : (Track.family R e X).label z = A.profile.label)
    (hm : (Track.family R e X).mass z = A.profile.mass)
    (hk : ∀ r h, ((Track.family R e X).label ((Track.family R e X).next z (last r h).child)).kind =
      .preliminary) (fee : ℕ) (finish : N.Raw → (Track.family R e X).Reply z)
    (sound : ∀ a, y.Good a → (Track.family R e X).Good z (finish a))
    {H : X.Job → Prop} {f : Inputs R c l t}

theorem safe (hf : Honest go f)
    (first : Safe X H z (probe.visits f))
    (cells : ∀ i j, Safe X H z ((row i j).visits f))
    (gate : ∀ r (g : ∀ a, Output N I a),
      (∀ i j, Sum.inl (i,j) ∈ (program fee A S base).requests g →
        Good A S y (.inl (i,j)) (g (.inl (i,j)))) →
      ∀ h, Sum.inr h ∈ (program fee A S base).requests g →
        Relative.Relations.Good A S base r → Safe X H z [(last r h).child]) :
    Safe X H z ((assemble A S base y go row last probe many hl hm hk fee finish sound).visits f) := by
  let r := probe.body.run f
  let D := series A S base y go row last r
  let Q := program fee A S base
  have good := probe.valid f True.intro (fun q _ => hf.1 q) (fun w _ _ => hf.2 w)
  have rows := D.valid Q f (fun q _ => hf.1 q) (fun w _ _ => hf.2 w)
  intro w hw
  change w ∈ probe.visits f ++ D.visits Q f at hw
  rcases List.mem_append.mp hw with hp|hs
  · exact first w hp
  obtain ⟨⟨i,j⟩|h,ht,hv⟩ := List.mem_flatMap.mp hs
  · exact cells i j w hv
  exact gate r (D.answer f) (fun i j hij => rows _ hij) h ht good w hv

end Ordered

end GI.LogSquared.Wide.VectorEntry
end
