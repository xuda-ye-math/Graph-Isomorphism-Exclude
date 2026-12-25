module

public import Isomorphism.LogSquared.FrameRAM.BatchTest
public import GIMachine.First.Quartic.Terminal.Digits

@[expose] public section

/-! # Recover the label mass of a displayed subset without reading a hidden size -/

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

open scoped _root_.Classical
variable {l : ∀ i, List (a i).v.P.I} (h : Entry Γ a l)
    (B : ∀ i, Finset (a i).v.P.I) (mask : Mask Γ a l B)
include h mask

theorem Entry.maskSum : Num Γ (fun i => ∑ j ∈ B i, (a i).v.P.u j) := by
  let m := fun i => (l i).length
  have inc : Inclusion Γ (Γ.bindFin m) Sigma.fst := ⟨some,fun _ _ => rfl⟩
  let f := fun i (j : (a i).v.P.I) => bit (j ∈ B i) * (a i).v.P.u j
  have z := (mask inc Sigma.snd (Num.finIndex Γ m)).mul h.weight
  apply (h.count.sumFin (f := fun i j => f i ((l i).get j)) z).congr
  intro i
  have all : (l i).toFinset = Finset.univ :=
    Finset.eq_univ_of_forall fun j => List.mem_toFinset.mpr (h.full i j)
  rw [← Fin.sum_ofFn]
  simp only [List.get_eq_getElem]
  rw [List.ofFn_getElem_eq_map (l i) (f i),← List.sum_toFinset _ (h.distinct i),all]
  have eq : Finset.univ.filter (fun j => j ∈ B i) = B i := by ext; simp
  calc
    _ = ∑ j ∈ Finset.univ.filter (fun j => j ∈ B i), (a i).v.P.u j := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro j _
      by_cases e : j ∈ B i
      · dsimp only [f]
        rw [bit_true e,one_mul,ite_eq_left e]
      · dsimp only [f]
        rw [bit_false e,zero_mul,ite_eq_right e]
    _ = _ := by rw [eq]

end Node

end GI.LogSquared.FrameRAM
end
