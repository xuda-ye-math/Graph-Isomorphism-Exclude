module

public import GIReduce.Bound.Ordinary.TopPrincipal.Selection.SmallGroup
public import GIReduce.Bound.Ordinary.TopPrincipal.Formal.Product

@[expose] public section

/-!
# Charging the moving rows to distinct original slots

The local group is defined at the representative of a slot orbit.
Conjugation along the saved transporter identifies the two simple
factors. The row can therefore be charged to its own original slot.
-/

namespace GI.Vector.Affine.Frame.Selection.AtomLabel

open GI.Vector.Coordinates

variable {p d a R : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0} p P d} {K : N.NormalNode}
    {A : N.Packing K a R} {z : Selection A} {H : Subgroup N.G}
    (D : z.AtomLabel H) (O : SlotOrbit D.split.moving)
    (Q : ∀ j : O.Rep, D.GroupAt (O.embed j))

theorem same_factor (x : D.Small) :
    Nonempty (z.family.T x.val ≃* z.family.T (O.embed (O.kind x)).val) := by
  have h : z.π (O.transport x).val x.val = (O.embed (O.kind x)).val :=
    congrArg Subtype.val (O.kind_target x)
  rw [← h]
  exact ⟨z.factorEquiv _ _⟩

theorem localSource (x : D.Small) :
    IsSection (MulAut (z.family.T x.val)) (Q (O.kind x)).L := by
  obtain ⟨e⟩ := D.same_factor O x
  exact (Q (O.kind x)).source.along_injective (MulAut.congr e.symm).toMonoidHom
    (MulAut.congr e.symm).injective

variable [DecidableEq z.family.I]

theorem localProduct_source (x : D.Small) :
    IsSection (MulAut (z.family.T x.val))
      (LocalProduct.groups (fun j => (Q j).L) (O.kind x)) :=
  LocalProduct.liftSection _ _ (D.localSource O Q x)

theorem localProduct_size (j : O.Rep) :
    Nat.card (LocalProduct.groups (fun j => (Q j).L) j) ≤
      2 ^ (100000 * (GI.Faithful.Ordinary.Elementary.Completion.Ticket.adaptive d
        N.dimension).r ^ 2) :=
  (LocalProduct.size _ _).le.trans (Q j).size

end GI.Vector.Affine.Frame.Selection.AtomLabel
