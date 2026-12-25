module

public import Isomorphism.LogSquared.FactorRAM.Branches

@[expose] public section

/-! # Identifying the two recovered preimages with the actual first matches -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.FactorPlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.First.Quartic.Inflation
open GI.RAM.Quartic GI.RAM.Quartic.Focus GI.Faithful GI.Faithful.Ordinary
open GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.LogSquared.Feedback GI.LogSquared.Wide.Focused

open GI.Tables GI.Tables.Fixed GI.Faithful.Ordinary.Table.Local
open GI.Vector.Homogeneous.Terminal

open GI.LogSquared.Wide.Wire.TablesRun GI.ChiefStep Factors.FirstLayer
open GI.RAM.Quartic.Aligned.Common
open GI.Graph.FirstPlans.Frame.Layers (packet columns)
open GI.Quartic.OrdinaryRAM (Call)

variable {α : Type} {Γ : Formula.Context α}

open GI.LogSquared.Wide.Wire.Cascade (allowance capacity)

open GI.Abelian.Realize

open GI.Quartic.Large.Linear.Engine.Order (binary_order)
open GI.RAM.First.Quartic.Inflation.Affine.Principal (equal_num)

namespace Small

open GI.Tables.Label.Decode
open GI.RAM.First.Atom.General.Paired (view)

variable {m : ℕ}

variable (c : SmallAlt.Plan m) (v : Atom.View) (s : List v.G)

theorem inverse {x y : v.G}
    (good : PairTest.Graph [(x,c.a),(y,c.b)]) :
    let e := PairTest.recover v.D (SmallAlt.natural m) _ good
    e.symm c.a = x ∧ e.symm c.b = y := by
  obtain ⟨f,hf⟩ := good
  change PairTest.backward v.D (SmallAlt.natural m) [(x,c.a),(y,c.b)] c.a = x ∧
    PairTest.backward v.D (SmallAlt.natural m) [(x,c.a),(y,c.b)] c.b = y
  rw [(PairTest.computed _ _ _ hf).2]
  have mem (z : v.G × Alt m) (hz : z ∈ [(x,c.a),(y,c.b)]) : f z.1 = z.2 :=
    hf.le (Subgroup.subset_closure hz)
  exact ⟨f.symm_apply_eq.mpr (mem (x,c.a) (by simp)).symm,
    f.symm_apply_eq.mpr (mem (y,c.b) (by simp)).symm⟩

variable [Finite v.G] (hs : listGroup s = ⊤) (e : v.G ≃* Alt m)

theorem success (h : c.search v.D s hs = some e) :
    fits (m := m) v s ∧ first v s = some (e.symm c.a) ∧
      second c v s (e.symm c.a) = some (e.symm c.b) := by
  by_cases ok : fits (m := m) v s
  · refine ⟨ok,?_⟩
    have ho : Sift.order (ChainElements.chain v.D s) = m.factorial / 2 := ok
    simp only [SmallAlt.Plan.search,dite_eq_left ho] at h
    split at h
    · contradiction
    rename_i x hx
    split at h
    · contradiction
    rename_i y hy
    have he := Option.some.inj h
    subst e
    obtain ⟨ha,hb⟩ := inverse c v (x := x) (y := y)
      (PairTest.sound ((SmallAlt.size v.D s hs).symm.trans ho) c.card c.top
        ((c.trial_spec v.D x y).mp (List.find?_some hy)).2)
    rw [ha,hb]
    exact ⟨hx,hy⟩
  rw [wrong c v s hs ok] at h
  contradiction

end Small

end GI.LogSquared.Wide.Wire.FactorPlay
end
