module

public import GIReduce.Abelian.Heavy.Lists
public import GIReduce.Bound.Height.Factors.Transport
public import GIReduce.Bound.Height.Rows.Size

@[expose] public section

/-!
# Conjugation on the numbered simple quotients

The generator lists live on a permutation cover. The denominator is
used only to select simple kernels and to certify their transport.
Transport computes both the new index and the simple isomorphism.
-/

namespace GI.Abelian.Heavy.Compute.Central

open GI.Height.Compute GI.Service GI.Vector.Affine.Search Subgroup Function

structure Board (G X : Type) [Group G] [Fintype X] where
  domain : Domain G X
  A : Subgroup G
  [normalA : A.Normal]
  W : Subgroup G
  [normalW : W.Normal]
  gens : List W
  generated : listGroup gens = ⊤
  factors : Enumeration ((QuotientGroup.mk' A).comp W.subtype) (Fintype.card X)

attribute [instance] Board.normalA Board.normalW

namespace Board

variable {G X : Type} [Group G] [Fintype X] (F : Board G X)

abbrev Index := F.factors.Index
abbrev Atom (i : F.Index) := F.factors.target i
abbrev proj (i : F.Index) := F.factors.p i

theorem kernel_iff (w : F.W) :
    w ∈ ((QuotientGroup.mk' F.A).comp F.W.subtype).ker ↔ w.val ∈ F.A :=
  QuotientGroup.eq_one_iff _

def carry (g : G) :
    Carry ((QuotientGroup.mk' F.A).comp F.W.subtype)
      ((QuotientGroup.mk' F.A).comp F.W.subtype) where
  map := MulAut.conjNormal g
  respects w := by
    change QuotientGroup.mk' F.A (g * w.val * g⁻¹) = 1 ↔ QuotientGroup.mk' F.A w.val = 1
    rw [map_mul, map_mul, map_inv, mul_inv_eq_one, mul_eq_left]

variable [DecidableEq X] [DecidableEq G]

def transport (g : G) : F.factors.Transport F.factors (F.carry g) :=
  F.factors.transport _ _ (F.domain.restrict F.W) F.gens F.generated
    (F.domain.restrict F.W) F.gens F.generated

def move (g : G) (i : F.Index) : F.Index := (F.transport g).slots i

def iso (g : G) (i : F.Index) : F.Atom i ≃* F.Atom (F.move g i) :=
  (F.transport g).value i

theorem iso_proj (g : G) (i : F.Index) (w : F.W) :
    F.iso g i (F.proj i w) = F.proj (F.move g i) (MulAut.conjNormal g w) :=
  (F.transport g).exact i w

theorem move_kernel (g : G) (i : F.Index) (w : F.W) :
    F.proj (F.move g i) (MulAut.conjNormal g w) = 1 ↔ F.proj i w = 1 := by
  rw [← F.iso_proj, map_eq_one_iff _ (F.iso g i).injective]

theorem move_one (i : F.Index) : F.move 1 i = i := by
  apply F.factors.injective
  apply Subgroup.ext
  intro w
  simpa only [MonoidHom.mem_ker, map_one, MulAut.one_apply] using F.move_kernel 1 i w

theorem move_mul (g h : G) (i : F.Index) : F.move (g*h) i = F.move g (F.move h i) := by
  apply F.factors.injective
  apply Subgroup.ext
  intro x
  obtain ⟨w, rfl⟩ := (MulAut.conjNormal (g*h) : MulAut F.W).surjective x
  change F.proj (F.move (g*h) i) _ = 1 ↔ F.proj (F.move g (F.move h i)) _ = 1
  rw [F.move_kernel, map_mul, MulAut.mul_apply, F.move_kernel, F.move_kernel]

theorem fixed_iso (g : G) (i : F.Index) (hi : F.move g i = i) :
    ∃ e : MulAut (F.Atom i), ∀ w, e (F.proj i w) = F.proj i (MulAut.conjNormal g w) := by
  have h : ∃ e : F.Atom i ≃* F.Atom (F.move g i),
      ∀ w, e (F.proj i w) = F.proj (F.move g i) (MulAut.conjNormal g w) :=
    ⟨F.iso g i, F.iso_proj g i⟩
  rwa [hi] at h

end Board
end GI.Abelian.Heavy.Compute.Central
