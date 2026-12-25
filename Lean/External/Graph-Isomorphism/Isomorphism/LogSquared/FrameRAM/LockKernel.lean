module

public import Isomorphism.LogSquared.FrameRAM.TransversalCompare

@[expose] public section

/-! # Compute the kernel generators before the two list compressions -/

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

variable [∀ i, Finite (G i)] (mem : ∀ i, List (G i) → G i → Bool)
    (hm : ∀ i, MembershipSpec (mem i))
    (check : ∀ i, Tail.group (c i) → Bool)
    (ok : ∀ i g, check i g = true ↔ g ∈ (N i).subgroupOf (Tail.group (c i)))
    {cap : α → ℕ} (cost : Num Γ cap)
    (index : ∀ i, ((N i).subgroupOf (Tail.group (c i))).index ≤ cap i)
include hn hv hc hy hr cost index in
theorem kernel :
    PermList Γ (fun i => (smallGenerators ((N i).subgroupOf (Tail.group (c i))) (check i)
      (ok i) (Tail.gens (c i) (hm i)) (cap i)).map (restriction (v i) (c i))) :=
  Solvable.Selection.small_word _ (fun i => restriction (v i) (c i))
    (fun i => Tail.gens (c i) (hm i)) check ok hn cost
    (generators v hv c hn hc mem hm) index (compare v hv c hn N ys hy hr)

end Transversal

end GI.LogSquared.FrameRAM
end
