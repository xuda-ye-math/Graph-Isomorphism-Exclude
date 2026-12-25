module

public import Isomorphism.LogSquared.FrameRAM.GradeInput
public import GIMachine.Quartic.Solvable.Selection.Cosets
public import GIMachine.Window.Canonical

@[expose] public section

/-! # Read the recompressed generators of the successive ticket stabilizer -/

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

abbrev restriction {G : Type} [Group G] {n : ℕ} (v : G →* Perm n)
    (c : GeneratorCoset G) := v.comp (Tail.group c).subtype

include hv hn hc in
theorem generators (mem : ∀ i, List (G i) → G i → Bool) (hm : ∀ i, MembershipSpec (mem i)) :
    PermList Γ (fun i => (Tail.gens (c i) (hm i)).map (restriction (v i) (c i))) := by
  apply Word.congr (hc.compressed hn)
  intro i
  apply congrArg (Codec.permutation (n i)).list.put
  have a := GI.RAM.Window.compress_map (v i) (hv i) (hm i) groupMember_spec (c i).generators
  refine a.trans ?_
  exact ((List.map_map (f := ⇑(Tail.group (c i)).subtype) (g := ⇑(v i))
    (l := Tail.gens (c i) (hm i))).symm.trans
    (congrArg (List.map (v i)) (liftList_map _ _ (listGroup_compressWith (hm i) (c i).generators).le))).symm

end Transversal

end GI.LogSquared.FrameRAM
end
