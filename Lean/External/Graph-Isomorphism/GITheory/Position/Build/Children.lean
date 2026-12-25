module

public import GITheory.Position.Build.Partition

@[expose] public section

/-!
# The nested family of transitive pieces

The child relation is derived from a maximal invariant partition.
Triviality of the induced action implies setwise preservation of every
child. These are precisely the two links used by the marking proof.
-/

noncomputable section
namespace GI.Position.LocalAction.Partition

variable {S X : Type*} [Group S] {D : Slots S X} {R : LocalAction D} {P : R.Piece} (A : Partition P)

theorem translate (g : R.stab P.val) (x : P.val) :
    A.children.toPerm g (Quotient.mk A.rel x) =
      Quotient.mk A.rel ⟨R.move g.val x.val,(g.property x.val).mpr x.property⟩ := by
  rw [RightAction.toPerm_apply, children, RightAction.onBlocks_mk]
  exact congrArg (Quotient.mk A.rel) (Subtype.ext (by
    rw [R.internal_val, Subgroup.coe_inv, inv_inv]))

theorem carry (g : R.stab P.val) (y : A.Y) (x : X) :
    R.move g.val x ∈ A.block (A.children.toPerm g y) ↔ x ∈ A.block y := by
  rw [A.mem_block,A.mem_block]
  constructor
  · rintro ⟨hx,he⟩
    have h := (g.property x).mp hx
    refine ⟨h,(A.children.toPerm g).injective ?_⟩
    rw [A.translate]
    exact he
  · rintro ⟨hx,rfl⟩
    exact ⟨(g.property x).mpr hx,(A.translate g ⟨x,hx⟩).symm⟩

theorem stable (g : R.stab P.val) (y : A.Y) (h : A.children.toPerm g y = y) :
    g.val ∈ R.stab (A.block y) := by
  intro x
  simpa only [h] using A.carry g y x

def piece (y : A.Y) : R.Piece := by
  refine ⟨A.block y,A.block_nonempty y,?_⟩
  intro x hx z hz
  obtain ⟨hx',he⟩ := A.mem_block.mp hx
  obtain ⟨hz',he'⟩ := A.mem_block.mp hz
  obtain ⟨g,hg,hgz⟩ := P.property.moves x hx' z hz'
  refine ⟨g,A.stable ⟨g,hg⟩ y ?_,hgz⟩
  rw [← he,A.translate]
  have heq : (⟨R.move g x,(hg x).mpr hx'⟩ : P.val) = ⟨z,hz'⟩ := Subtype.ext hgz
  exact (congrArg (Quotient.mk A.rel) heq).trans (he'.trans he.symm)

def family : Finset R.Piece :=
  let := Fintype.ofFinite A.Y
  Finset.univ.map ⟨A.piece, fun _ _ h => A.block_injective (congrArg Subtype.val h)⟩

theorem in_family {Q : R.Piece} : Q ∈ A.family ↔ ∃ y, A.piece y = Q := by
  simp only [family,Finset.mem_map,Finset.mem_univ,true_and]
  rfl

theorem card_family : A.family.card = Nat.card A.Y := by
  let := Fintype.ofFinite A.Y
  rw [family, Finset.card_map, Finset.card_univ, Nat.card_eq_fintype_card]

theorem size_family {Q : R.Piece} (h : Q ∈ A.family) : Q.val.card = A.d := by
  obtain ⟨y,rfl⟩ := A.in_family.mp h
  exact A.size y

def obs : Observation S where
  C := R.stab P.val
  Q := Equiv.Perm A.Y
  group := inferInstance
  finite := inferInstance
  act := A.children.toPerm

theorem silent (y : A.Y) : A.obs.silent ≤ R.stab (A.block y) := by
  rintro _ ⟨g,hg,rfl⟩
  have he : A.children.toPerm g = 1 := MonoidHom.mem_ker.mp hg
  exact A.stable g y (by rw [he]; rfl)

end GI.Position.LocalAction.Partition
