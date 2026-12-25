module

public import Isomorphism.LogSquared.FrameRAM.TransversalBasis

@[expose] public section

/-! # Compare cosets in the current stabilizer by membership in the ambient residual group -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

open GI.Service GI.RAM.First.Affine.Chart Blocks.Sections
namespace Transversal
variable {G : α → Type} [∀ i, Group (G i)] {n : α → ℕ}
    (v : ∀ i, G i →* Perm (n i)) (hv : ∀ i, Function.Injective (v i))
    (c : ∀ i, GeneratorCoset (G i))
    (hn : Num Γ n) (hc : PermList Γ (fun i => (c i).generators.map (v i)))

variable (N : ∀ i, Subgroup (G i)) (ys : ∀ i, List (G i)) (hy : ∀ i, listGroup (ys i) = N i)
    (hr : PermList Γ (fun i => (ys i).map (v i)))

include hv hn hy hr in
theorem compare :
    Seed.Matches Γ (fun i => cosets ((N i).subgroupOf (Tail.group (c i))))
      (fun _ => QuotientGroup.mk 1) (fun i => restriction (v i) (c i)) := by
  intro β Δ e r he g h hg hh
  have d := hn.pull (Δ := Δ) e r he
  have t : PermList Δ (fun z => (ys (e z)).map (v (e z))) := Word.pull hr e r he
  have a : Scan.Table Δ (fun z => v (e z) (g z).val) := hg
  have b : Scan.Table Δ (fun z => v (e z) (h z).val) := hh
  apply (t.member (a.mul (b.inv d) d) d).congr
  intro z
  simp only [cosets_iff,← map_inv,← map_mul,listGroup_map,Subgroup.mem_map_iff_mem (hv _),
    hy,Subgroup.mem_subgroupOf,Subgroup.coe_mul,Subgroup.coe_inv]

end Transversal

end GI.LogSquared.FrameRAM
end
