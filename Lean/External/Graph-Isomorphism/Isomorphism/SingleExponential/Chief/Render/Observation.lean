module

public import Isomorphism.SingleExponential.Chief.Render.Task
public import Isomorphism.SingleExponential.Chief.Rows.Columns
public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Restore.Direct

@[expose] public section

/-!
# Measuring the two actual orbits in a mixed coordinate

The scalar comparison is made in the projected space. For each
translated input, first compute the genuine ambient action and then
read the projected coordinates. No representative of the projective
wreath action is used to choose a scalar.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Terminal.SingleExponential

open Formula Image GI.Faithful GI.Vector.Affine GI.RAM.Quartic
open ChiefScan.Layers
open scoped Classical

attribute [local instance] Frame.FourthPower.spaceGroup Frame.FourthPower.spaceModule

-- No row traversal here inspects the recognition search.
attribute [local irreducible] Frame.Chief.letterCount

variable (aux : GI.RAM.Auxiliary.SingleExponential.Solver)

namespace Point

variable {d : ℕ} (z : Point d) [Nontrivial z.M.V] (r : z.Row)

abbrev observePrime : Module (ZMod (z.restoreTask r aux).p) (z.restoreTask r aux).V :=
  inferInstanceAs (Module (ZMod z.p) ((z.atom r).family.W (z.atom r).label))

attribute [local instance] observePrime

theorem observeTower : IsScalarTower (ZMod (z.restoreTask r aux).p)
    (z.restoreTask r aux).F (z.restoreTask r aux).V :=
  inferInstanceAs (IsScalarTower (ZMod z.p) z.M.powerBase.K
    ((z.atom r).family.W (z.atom r).label))

end Point

attribute [local instance] Point.observePrime Point.observeTower

variable {α : Type} {Γ : Context α} {d : α → ℕ} {z : ∀ i, Point (d i)}
    [∀ i, Nontrivial (z i).M.V] (w : Shown Γ z)
    (r : ∀ i, (z i).Row)

include w in
theorem Shown.restoreVisible
    {coords : ∀ i, GI.FiniteAlgebra.Coordinates (ZMod (z i).p)
      (((z i).atom (r i)).family.W ((z i).atom (r i)).label)}
    (hc : JointColumns Γ (M := fun i => (z i).M) (fun i => (z i).u)
      (fun i => (z i).job) (fun i => (z i).C) (fun i => (z i).main) r coords) :
    ∃ a, Restore.Visible Γ (fun i => (z i).restoreTask (r i) aux) a := by
  refine ⟨_,Restore.directVisible (fun i => (z i).restoreTask (r i) aux)
    coords w.data.degree hc.chart.space
    (hc.powerRow (v := fun i => (z i).y.source) w.left) ?_⟩
  intro β Δ e a he g hg
  have w' := w.pull e a he
  have hc' := hc.weaken (Δ := Δ) (e := e) ⟨a,he⟩
  exact ⟨hc'.genuineRow (v := fun i => (z (e i)).y.source) w'.left g hg,
    hc'.genuineRow (v := fun i => (z (e i)).y.target) w'.right g hg⟩

end GI.RAM.First.Quartic.Inflation.Affine.Terminal.SingleExponential
