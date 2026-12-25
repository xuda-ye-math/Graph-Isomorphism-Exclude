module

public import GIReduce.Bound.Enumeration.Ordinary.Cells
public import GIReduce.Bound.Enumeration.Ordinary.Actions
public import GITheory.FPT.Classification
public import Isomorphism.First.Quartic.First.Linear.Jobs.VectorRAM.Terminal.Size
public import Isomorphism.First.Quartic.Ordinary.Order.Width
public import GIMachine.First.Atom.Number

@[expose] public section

/-!
# Testing the exact stopping condition without materializing large indices

The two group orders have polynomial binary length. Comparing the
upper order with the lower order times the transversal cap gives
exactly the test used by the installed terminal, including equality
at the cap. Only the small side constructs representatives.
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

variable {cellPower : ℕ} [GI.Enumeration.Cells cellPower]

namespace GI.Quartic.Large.Linear.Jobs.VectorRAM

open GI.RAM GI.RAM.Formula GI.Quartic.OrdinaryRAM
open GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
open GI.Faithful.Ordinary.Frame.Enumeration GI.Tasks
open GI.Faithful.Ordinary.Elementary GI.Faithful.Ordinary.Elementary.LinearSolver
open scoped IsMulCommutative GI.Faithful.Layer.Slice

attribute [local instance] Task.typeDecidable Task.typeFintype

variable {d e k : ℕ} {hd : 5 ≤ d} {t : Raised.Plan} {U : Installation t e hd k}
    {j : Internal d} {R : Frame j}

open GI.Vector.Homogeneous (Relative)

namespace Endgame

open GI.RAM.First GI.RAM.First.Image
open GI.Quartic.Model.Reduced.Installed
open GI.Faithful.Ordinary.Frame.Enumeration.Model (plan width budgetGrants)
open GI.Quartic.Model.Installed (localPlan)
open GI.Vector.Homogeneous GI.Vector.Homogeneous.Terminal

variable {main : GI.CFSG.Factors} {α β : Type} {Γ : Context α}

open GI.Position.Batches GI.Vector.Homogeneous.Relative
open GI.RAM.Quartic.Binary

theorem cover_bound {G : Type} [Group G] (H : Subgroup G) (l : List G) (h : Covers H l) :
    H.index ≤ l.length := by
  let f : Fin l.length → G ⧸ H := fun i => QuotientGroup.mk (l.get i)⁻¹
  have surj : Function.Surjective f := by
    intro q
    obtain ⟨g,rfl⟩ := QuotientGroup.mk_surjective q
    obtain ⟨r,hr,hg⟩ := h g⁻¹
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hr
    exact ⟨i,(QuotientGroup.eq.mpr hg).symm⟩
  rw [Subgroup.index_eq_card]
  exact (Nat.card_le_card_of_surjective f surj).trans_eq (Nat.card_fin _)

variable {T : Schedule}

namespace Scene

variable (x : Scene T)

abbrev index := Enumerate.index x.N x.S.gens

theorem small : x.index ≤ x.size ^ 12 ↔ x.reps ≠ [] := by
  refine ⟨fun hi h => (Threshold.empty x.S.gens h).not_ge hi,fun h => ?_⟩
  obtain ⟨hl,hc⟩ := Threshold.complete x.S.gens h
  rw [index,Enumerate.index_eq]
  exact (cover_bound _ _ hc).trans hl

def view : Atom.View where
  G := x.N.G
  X := _
  D := x.N.domain
  n := x.parent.n
  e := x.N.number
  order := Atom.View.number_order _ x.N.domain.nodup x.N.domain.covers

theorem acts : x.view.act = cover x.N := rfl

end Scene

theorem Input.small {x : α → Scene T} (h : Input Γ x)
    (bound : Num Γ (fun i => (x i).size ^ 12)) :
    Num Γ (fun i => bit ((x i).reps ≠ [])) := by
  let v := fun i => (x i).view
  let s := fun i => (x i).N.gens
  let b := fun i => (x i).S.gens
  have hn : Num Γ (fun i => (v i).n) := h.core.data.degree
  have hs := Engine.Order.binary_order v s hn h.core.data.columns.gens
  have hb := Engine.Order.binary_order v b hn h.lifts
  have sub : ∀ i, listGroup (b i) ≤ listGroup (s i) := by
    intro i
    rw [show listGroup (s i) = ⊤ from (x i).N.generated]
    exact le_top
  have test := Engine.Order.scaled v b s sub
    (GI.RAM.Quartic.Binary.mul (ofNum bound) hb) hs
  exact test.congr fun i => congrArg bit (propext (x i).small)

end Endgame

end GI.Quartic.Large.Linear.Jobs.VectorRAM

