module

public import Isomorphism.LogSquared.FrameRAM.PivotSize

@[expose] public section

/-! # A batch only needs to constrain the differences among retained answers -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

namespace Node
attribute [local instance] restrict tower
variable {a : α → Node}

open Support
variable (v : Node)
abbrev axes := named v.v.P.L v.v.q.incl
abbrev passiveMap := (perm v.v.q.incl).toPerm
abbrev labels := label v.v.q.incl
abbrev inside (B : Finset v.v.P.I) := supported v.passiveMap v.labels B

theorem detects : Labels v.axes v.passiveMap v.labels := labeled _ _ v.v.q.injective

def Restricts (B : Finset v.v.P.I) (L : Set v.H) : Prop :=
  ∀ P : Subgroup v.H, v.axes.eligible v.z.t P → P ≤ v.inside B →
    ∀ x ∈ L, (∀ g ∈ P, g*x ∈ L) →
      ∀ g ∈ P, g ∈ mixedSet v.v.q.task.action v.C v.left v.left

theorem Restricts.mono {v : Node} {B : Finset v.v.P.I} {L R : Set v.H}
    (h : v.Restricts B L) (e : R ⊆ L) : v.Restricts B R :=
  fun P hp he x hx g => h P hp he x (e hx) (fun y hy => e (g y hy))

theorem safe_of_batches (l : List v.v.P.I) (full : ∀ i, i ∈ l)
    (k : ℕ) (hk : k = 4*v.z.t) (c : GeneratorCoset v.H)
    (all : ∀ j, v.Restricts (v.batch l k j) c.solutions) : v.safe c := by
  classical
  intro Y hy he g hg
  let J := v.ambient c
  let P := Y.map J.subtype
  have _ := he.1
  have _ : Group.IsPerfect P := Group.IsPerfect.map _
  have hp : P ≤ v.passiveMap.ker := by
    rintro _ ⟨w,hw,rfl⟩
    exact hy hw
  have hm : v.axes.movement P ≤ 4*v.z.t :=
    (Passive.amount v.axes J.subtype Y).le.trans he.2
  obtain ⟨j,hj⟩ := Support.complete l full (v.axes.support P)
    (((v.axes.support_le P).trans hm).trans_eq hk.symm)
  have hb : P ≤ v.inside (v.batch l k j) := by
    intro u hu
    apply (supported_iff _ _ _ _).mpr
    refine ⟨hp hu,fun i hi => inactive v.axes _ _ v.detects i (fun h => hi ?_) hu⟩
    rw [batch,hj]
    exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
  apply all j P ⟨inferInstance,hm⟩ hb c.rep (mem_rightSet_self _ _) _ g.val
    (Subgroup.mem_map_of_mem _ hg)
  rintro _ ⟨w,_,rfl⟩
  exact (mul_mem_rightSet _ _ _).mpr w.property

end Node

end GI.LogSquared.FrameRAM
end
