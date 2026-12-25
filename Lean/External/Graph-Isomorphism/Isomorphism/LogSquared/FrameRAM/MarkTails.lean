module

public import Isomorphism.LogSquared.FrameRAM.MarkSilent

@[expose] public section

/-! # Read the silent subgroup and one representative for each of its cosets -/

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

open GI.Service GI.LogSquared.Positions
open GI.LogSquared.Wide.Wire.CoordinatePlay.PrefixRead
open scoped _root_.Classical
namespace Sheet
variable {b : α → Sheet}

theorem Read.kernel (h : Read Γ b) :
    PermList Γ (fun i => (b i).kernel.map (b i).repr) := by
  apply Word.congr h.gens
  intro i
  exact congrArg (Codec.permutation _).list.put
    ((congrArg (List.map ⇑(b i).node.act) (liftList_map (b i).group (b i).s
      ((b i).correct.le.trans (b i).included)).symm).trans List.map_map)

theorem Read.test (h : Read Γ b) :
    RowScan.Test (fun i => (b i).repr) (fun i => (b i).silent) Γ := by
  intro β Δ e inc g hg
  apply ((h.pull inc).gens.member hg (h.data.degree.weaken inc)).congr
  intro i
  change bit ((b (e i)).node.act (g i).val ∈ listGroup ((b (e i)).s.map (b (e i)).node.act)) = _
  rw [listGroup_map,Subgroup.mem_map_iff_mem (b (e i)).node.faithful,(b (e i)).correct]
  rfl

theorem Read.reps (h : Read Γ b) (z : ∀ i, (b i).Hit)
    (n : α → ℕ) (hn : Num Γ n) (hi : ∀ i, (b i).K.index ≤ n i) :
    PermList Γ (fun i => ((z i).reps (n i)).map (b i).repr) := by
  let _ : ∀ i, Finite (b i).node.H := fun i => Finite.of_injective _ (b i).node.faithful
  let p := fun i => (b i).repr
  let L := fun i => (b i).silent
  have ht : GI.RAM.First.Affine.Chart.Seed.Matches Γ (fun i => cosets (L i))
      (fun _ => QuotientGroup.mk 1) p := RowScan.matchesOfTest p h.data.degree L h.test
  exact Solvable.Selection.tails_word L p (fun i => (z i).success.gens)
    (fun i g => decide (g ∈ L i)) (fun _ _ => decide_eq_true_iff) h.data.degree hn
    (h.parts z).1 (fun i => (b i).bound _ (hi i)) ht

end Sheet

end Node

end GI.LogSquared.FrameRAM
end
