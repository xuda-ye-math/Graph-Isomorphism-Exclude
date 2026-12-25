module

public import Isomorphism.LogSquared.FrameRAM.LockReduce
public import GIReduce.LogSquared.Positions.TreePassiveSeeds

@[expose] public section

/-! # Lift the final compressed list to the entire local subgroup -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

open GI.Service Blocks Blocks.Sections

namespace Transversal
variable {G A k : α → Type} [∀ i, Group (G i)] [∀ i, Ring (A i)] [∀ i, Field (k i)]
    [∀ i, Algebra (k i) (A i)] {p : ∀ i, Layer (A i) (k i) (G i)}
    {b n : α → ℕ} (v : ∀ i, G i →* Perm (n i)) (hv : ∀ i, Function.Injective (v i))
    (t : ∀ i, Presentation (p i) (b i)) (r : ∀ i, (t i).I)
    (hn : Num Γ n)
    (hs : PermList Γ (fun i => ((lockList (t i) (r i)).map (t i).τ).map (v i)))
    (hk : PermList Γ (fun i => (t i).kernel.map (v i)))
include hv hn hs hk

theorem seeds :
    PermList Γ (fun i => (lockSeeds (t i) (r i)).entries.map (fun g => v i g.val)) := by
  let _ : ∀ i, DecidableEq (G i) := fun i => (t i).eqG
  have h : PermList Γ (fun i => (lockLifts (t i) (r i)).map (v i)) := by
    apply Word.congr (hs.append hk)
    intro i
    simp only [lockLifts, List.map_append]
  apply Word.congr (reduced v hv (fun i => (t i).domain) _ hn h)
  intro i
  apply congrArg (Codec.permutation (n i)).list.put
  have eq := (listGroup_compressWith (t i).domain.member_iff _).trans
    (lockLifts_eq (t i) (r i))
  exact ((List.map_map (f := ⇑(upstairs (t i).D (r i) (t i).π).subtype) (g := ⇑(v i))
    (l := (lockSeeds (t i) (r i)).entries)).symm.trans
    (congrArg (List.map (v i)) (liftList_map _ _ eq.le))).symm

end Transversal

end GI.LogSquared.FrameRAM
end
