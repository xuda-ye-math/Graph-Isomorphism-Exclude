module

public import GIReduce.Bound.Ordinary.Elementary.Coordinates.Quadruple
public import GIReduce.Bound.Ordinary.TopPrincipal.Selection.AtomLabel
public import GIReduce.Bound.Ordinary.TopPrincipal.Decompose.Presentation

@[expose] public section

/-!
# Formal groups of the ordered quadruples

The stabilizer of a complete coordinate label can be any subgroup
fixing its simple-slot component. Extra conditions imposed by the
line slots are allowed. The tests and size estimates use the natural
letter models of the compressed slots.
-/

noncomputable section

namespace GI.Vector.Coordinates.SimpleSlots

open GI.Vector.Affine.Frame GI.Vector.Source.Atoms Module

variable {p d b R : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Affine.Frame.{0,0} p P d} {K : N.NormalNode} {A : N.Packing K b R}
    {z : Selection A} {E : Type} [Field E] [Algebra N.powerBase.K E]
    {D : z.Presentation E} (S : SimpleSlots D.motion)
    (a : S.Label) (H : Subgroup N.G) (hf : ∀ g : H, S.labels.act a g.val = a)
    (model : ∀ i hi, z.family.T i ≃* alternatingGroup (S.slot i hi).Ω)
    (seven : ∀ i hi, 7 ≤ Nat.card (S.slot i hi).Ω)
    (he : ∀ i hi (g : z.slotStabilizer i),
      S.e g.val i i (z.slot_fixed i g) hi hi =
        (z.localPerm i (model i hi) (seven i hi) g)⁻¹)

def atom : z.AtomLabel H where
  C := S.C
  Ω i hi := (S.slot i hi).Ω
  seven := seven
  model := model
  B := S.B a
  stable g i := S.stable_size a (hf g) i _
  preserve i hi g j x := by
    let k := SlotOrbit.up z.π H i g
    have h := S.preserve a (g := k.val) (hf g.val) i hi (z.slot_fixed i k) j x
    rw [he] at h
    exact h

theorem charges (hs : N.action.Simple) (hn : 0 < N.dimension) :
    let L := S.atom a H hf model seven he
    L.subgroup.index ≤ N.dimension ^ 838 ∧
      2 ^ Fintype.card (Σ i, RetainedLetters (L.labels i)) ≤ N.dimension ^ 128 := by
  let L := S.atom a H hf model seven he
  exact L.charges hs hn (h := fun i => finrank E (D.V i.val))
    (fun i => (D.dimension i.val).le)
    (fun i j => S.retained a i.val (L.compressed i) j)

end GI.Vector.Coordinates.SimpleSlots
