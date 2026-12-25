module

public import GIReduce.Bound.Ordinary.Elementary.Coordinates.Atom
public import GIReduce.Bound.Ordinary.TopPrincipal.Alternating.Selected

@[expose] public section

/-!
# The formal atom labels on a selected matrix presentation

Every letter model and permutation comes from the selected
presentation. The only subgroup condition is stabilization of the
specified component of the ordered coordinate label.
-/

noncomputable section

namespace GI.Vector.Affine.Frame.Selection.Presentation

open GI.Vector.Coordinates GI.Vector.Source.Atoms

variable {p d b R : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0} p P d} {K : N.NormalNode} {A : N.Packing K b R}
    {z : Selection A} {E : Type} [Field E] [Algebra N.powerBase.K E]
    (D : z.Presentation E) (u : D.Actions)
    (a : (D.simpleSlots u).Label) (H : Subgroup N.G)
    (hf : ∀ g : H, (D.simpleSlots u).labels.act a g.val = a)

abbrev atoms : z.AtomLabel H :=
  (D.simpleSlots u).atom a H hf z.letterModel z.letterSeven z.letterMove_stabilizer

theorem atom_charges (hs : N.action.Simple) (hn : 0 < N.dimension) :
    let L := D.atoms u a H hf
    L.subgroup.index ≤ N.dimension ^ 838 ∧
      2 ^ Fintype.card (Σ i, RetainedLetters (L.labels i)) ≤ N.dimension ^ 128 :=
  (D.simpleSlots u).charges a H hf z.letterModel z.letterSeven z.letterMove_stabilizer hs hn

end GI.Vector.Affine.Frame.Selection.Presentation
