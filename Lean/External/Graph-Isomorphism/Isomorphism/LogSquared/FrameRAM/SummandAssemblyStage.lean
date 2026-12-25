module

public import Isomorphism.LogSquared.FrameRAM.SummandAssemblyContinue

@[expose] public section

/-! # From the strict source to one full metered change with a primary descent service -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

namespace Node
open GI.RAM.First.Quartic.LabelScheme
open scoped _root_.Classical
open GI.LogSquared.Models GI.LogSquared.Wide.Wire.CoordinatePlay.PrefixRead
open GI.Vector.Homogeneous.Split.Atoms
open GI.Quartic.Large.Linear.Jobs.VectorRAM.Core.Visible
open GI.LogSquared.CoreRAM Subgroup
namespace Summand
open GI.LogSquared.Wide.Wire GI.RAM.ShortRead GI.RadicalFree
namespace Assembly
variable {t W B r b : α → ℕ} {j : ℕ}
    (main : CFSG) (c : CoverFacts) (facts : PolarFacts) (service : PrimaryService)
    (ht : Num Γ t) (hr : Num Γ r)
    (lease : Num Γ b) (pay : ∀ i, 2^B i ≤ b i) (width : ∀ i, W i ≤ B i)
    (next : Continue Γ t W B r j)
include main c facts service ht hr lease pay width next

theorem change (s : α → Division)
    (m : ∀ i, Meter (t i) (W i) (B i) j (r i) (s i).v.profile)
    (h : Equipped Γ (fun i => (s i).v)) :
    Solved Γ (fun i => (s i).v) := by
  have k := Division.charged (s := s) main m hr lease pay h
  obtain ⟨_,_,_,_,_,entry,_,_,_,_,u⟩ := h
  have z := entry.toData
  let n := fun i => b i ^ Division.cost j
  have num : Num Γ n := Cap.fixed_power lease _
  have bound : ∀ i, (s i).group.index ≤ n i :=
    fun i => (s i).indexBound (m i) main (pay i)
  let cp := fun i => (m i).panel.prime
  let l := fun i => (s i).seeds (n i) (bound i)
  have top : ∀ i, listGroup (l i) = ⊤ := fun i => (s i).full _ _
  let a := fun i => (⟨s i,main,c,cp i,l i,top i⟩ : Assembly)
  let d := fun i => (a i).scene (m i) facts
  have read : Read Γ a := build k c facts cp l top (k.seeds z num bound)
  have ends : Endpoints Γ (fun i => (d i).route) := deliver (d := d) (W := W) (B := B) (j := j) (r := r) read m ht hr
    lease pay width next
  exact Scene.sweep (d := d) (n := n) read z u bound (k.tails z num bound)
    (branches (d := d) service ends)

theorem strict (v : α → Node)
    (m : ∀ i, Meter (t i) (W i) (B i) j (r i) (v i).profile)
    (h : Equipped Γ v) (gap : ∀ i, (v i).StrictInput) :
    Solved Γ v :=
  change main c facts service ht hr lease pay width next
    (fun i => Division.start (v i) (m i).solvable (gap i)) m h
end Assembly

end Summand

end Node

end GI.LogSquared.FrameRAM
end
