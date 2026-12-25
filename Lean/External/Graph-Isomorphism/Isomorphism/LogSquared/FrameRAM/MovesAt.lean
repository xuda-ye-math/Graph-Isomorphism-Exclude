module

public import Isomorphism.LogSquared.FrameRAM.MovesTest

@[expose] public section

/-! # Matrix lookup and serialization in every extension of the context -/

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
open GI.Service GI.RAM.ShortRead GI.RAM.Auxiliary.SingleExponential
open GI.Vector.Affine GI.RAM.First.Quartic.Inflation.Affine
namespace Moves
variable {p : ℕ} [Fact p.Prime] (a : Moves p)

theorem at_seed (j : Fin a.steps.length) :
    ((a.seeds.get (j.cast a.count.symm)).val).symm = a.steps.get j := by
  have e : (a.seeds.get (j.cast a.count.symm)).val = (a.steps.get j).symm := by
    have h := congrArg (fun l => l[j.val]?) a.expose
    rw [List.getElem?_map,labels,List.getElem?_map,List.getElem?_eq_getElem
      (show j.val < a.seeds.length from (j.cast a.count.symm).isLt),List.getElem?_eq_getElem j.isLt] at h
    exact Option.some.inj h
  rw [e]
  rfl

variable {p : α → ℕ} [∀ i, Fact (p i).Prime] {a : ∀ i, Moves (p i)}
variable (h : Read Γ a)
include h

theorem Read.atStep (j : ∀ i, Fin (a i).steps.length) (hj : Num Γ (fun i => (j i).val)) :
    BasisRAM.Map Γ (fun i => (a i).b) (fun i => (a i).b)
      (fun i => ((a i).steps.get (j i)).toLinearMap) := by
  refine ⟨h.base,h.base,?_⟩
  apply (h.input.image (fun i => (j i).cast (a i).count.symm) hj).congr
  intro i
  rw [← (a i).at_seed (j i)]
  rfl

omit h in
theorem assemble (h₀ : BasisRAM.Shown Γ (fun i => (a i).b))
    (l : Num Γ (fun i => (a i).steps.length))
    (read : ∀ {β : Type} {Δ : Formula.Context β} {e : β → α}, Inclusion Γ Δ e →
      ∀ j : ∀ i, Fin (a (e i)).steps.length, Num Δ (fun i => (j i).val) →
        BasisRAM.Map Δ (fun i => (a (e i)).b) (fun i => (a (e i)).b)
          (fun i => ((a (e i)).steps.get (j i)).toLinearMap)) : Read Γ a := by
  refine ⟨h₀,l,?_⟩
  let n := fun i => (a i).steps.length
  have inc : Inclusion Γ (Γ.bindFin n) Sigma.fst := ⟨some,fun _ _ => rfl⟩
  exact Affine.collect Codec.nat.list.list (fun i => (a i).steps) (fun i => (a i).entry)
    l (read inc Sigma.snd (Num.finIndex Γ n)).images
end Moves

end Node

end GI.LogSquared.FrameRAM
end
