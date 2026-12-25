module

public import GIReduce.Bound.LogSquared.Active.Price
public import GIReduce.Bound.Ordinary.Nonprincipal.Growth

@[expose] public section

/-!
# The preliminary orbit family descends from the original ticket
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

open GI.Abelian.Preliminary GI.Vector.Affine
variable (z : q.task.leaf.job.Seed)
    (hn : ¬ Principal q.task.leaf.frame.action q.task.leaf.job.f)

private theorem fromPeak {I : Type} [Fintype I] (K : I → Type)
    [∀ i, Group (K i)] [∀ i, Finite (K i)] (hp : peak K + 1 ≤ F.taskPotential) :
    GI.Tasks.Label.Step (label K) F.taskLabel :=
  ⟨peak_nonneg _,(add_le_add le_rfl (by norm_num : (1:ℝ)/2^15 ≤ 1)).trans hp⟩

include hi main ha hn

theorem orbitPrice (O : q.task.OrbitRows F z) :
    potential (q.task.OrbitK F z O) + 1 ≤ F.taskPotential := by
  obtain ⟨u⟩ := q.task.orbit_equiv F z hn ha O
  rw [potential.congr u]
  exact price q ha hi main (q.task.orbitLabel F z hn O)

theorem orbitPeak : peak (q.task.OrbitFamily F z) + 1 ≤ F.taskPotential := by
  let i := q.task.orbitBase F z
  have : Nontrivial (q.task.OrbitK F z i) :=
    Finite.one_lt_card_iff_nontrivial.mp (q.task.orbit_nontrivial F z hn ha i)
  have h₀ : 0 ≤ potential (q.task.OrbitK F z i) := by
    have hm : (1 : ℝ) ≤ GI.Height.mass (q.task.OrbitK F z i) := by
      exact_mod_cast GI.Height.mass.pos (q.task.OrbitK F z i)
    exact add_nonneg (Nat.cast_nonneg _) (Real.logb_nonneg (by norm_num) hm)
  apply le_sub_iff_add_le.mp
  exact peak_le _ (h₀.trans (le_sub_iff_add_le.mpr (orbitPrice q ha hi main z hn i)))
    (fun O _ => le_sub_iff_add_le.mpr (orbitPrice q ha hi main z hn O))

theorem orbitStep (hs : Mixed.Source y.frame F) :
    GI.Tasks.Label.Step (label (q.task.OrbitFamily F z)) y.frame.taskLabel :=
  fromPeak (F := y.frame) (q.task.OrbitFamily F z) ((orbitPeak q ha hi main z hn).trans hs.potential)


end GI.LogSquared.Wide.Active
end
