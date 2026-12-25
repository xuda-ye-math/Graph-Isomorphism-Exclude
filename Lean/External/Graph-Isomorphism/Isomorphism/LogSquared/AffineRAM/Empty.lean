module

public import Isomorphism.LogSquared.AffineRAM.Replay
public import GIMachine.Quartic.Affine.Descent.Zero

@[expose] public section

/-! # The zero-dimensional module returns a compressed generating list -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.ProjectionRAM.ModuleStep
open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.LogSquared.Feedback GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.RAM.First.Quartic.Inflation.Affine.Descent (Problem Positive Leaf)
open GI.RAM.First.Quartic.Inflation.Solvable (reply)
variable {α : Type} {Γ : Formula.Context α} {j : ℕ}
    {K : GI.LogSquared.Cyclic.Block}

open GI.Vector.Affine
open GI.RAM.First.Quartic.Inflation.Affine.Descent
open GI.RAM.First.Quartic.Inflation

namespace Split
variable (z : Problem j)

def trivial := true :: ((Codec.permutation z.m).list.put (compressGenerators (z.M.gens.map z.u)) ++
  (Codec.permutation z.m).put 1)

theorem compressed :
    Solvable.reply z.u (some ⟨compressWith (Sift.fastMember z.M.π z.M.points) z.M.gens,1⟩)
      = trivial z := by
  have he := Window.compress_map z.u z.view.faithful
    (Sift.fastMember_correct z.M.π z.M.faithful z.M.points z.M.full) groupMember_spec z.M.gens
  change (true :: ((Codec.permutation z.m).list.put
    ((compressWith (Sift.fastMember z.M.π z.M.points) z.M.gens).map z.u) ++
      (Codec.permutation z.m).put (z.u 1))) = _
  rw [← he,map_one]
  rfl

def zero (hn : ¬ 0 < z.M.dimension) : Answer z :=
  letI : Subsingleton z.M.V :=
    not_nontrivial_iff_subsingleton.mp (mt z.M.dimension_pos_iff.mpr hn)
  ⟨z.x.constant (fun _ => Subsingleton.elim _ _),[]⟩

theorem zero_eq (hn : ¬ 0 < z.M.dimension) : (zero z hn).output = trivial z := by
  have sub : Subsingleton z.M.V :=
    not_nontrivial_iff_subsingleton.mp (mt z.M.dimension_pos_iff.mpr hn)
  dsimp only [zero,Answer.output]
  unfold Job.constant
  split
  · exact compressed z
  · rename_i h
    exact (h (sub.elim _ _)).elim

theorem empty {z : α → Problem j} (h : Word Γ (fun i => (z i).input)) :
    Word Γ (fun i => trivial (z i)) := by
  have hd := (Problem.read z h).2
  exact (Word.bit Γ true).append
    (Word.append (hd.perms.compressed hd.degree) (Scan.Table.identity hd.degree))

end Split

end GI.LogSquared.ProjectionRAM.ModuleStep
end
