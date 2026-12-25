module

public import GITheory.Position.Batches.Mixed.Action

@[expose] public section

/-!
# A product of alternating groups on disjoint letter sets

The input is a partition of the supplied letter domain into factors of
size at least five. Restriction to its fibers and multiplication on the
disjoint supports give mutually inverse maps between the direct product
and the mixed ambient group.
-/

namespace GI.Position.Batches.Ordinary

open Equiv Mixed

variable {X ι : Type} [Fintype X] [DecidableEq X] [DecidableEq ι]

structure Letters (X ι : Type) [Fintype X] [DecidableEq ι] where
  color : X → ι
  large : ∀ i, 5 ≤ (Finset.univ.filter fun x => color x = i).card

namespace Letters

variable (A : Letters X ι)

def layout : Layout Unit X ι where
  color := A.color
  letter _ := true
  locals _ := ⊥
  trivial _ _ := rfl
  large i _ := A.large i

abbrev block (i : ι) := A.layout.fiber i
abbrev Product := ∀ i, alternatingGroup (A.block i)

def self (x : X) : A.block (A.color x) :=
  ⟨x,(A.layout.mem_fiber x _).mpr rfl⟩

def move (g : A.Product) (x : X) := ((g (A.color x)).val (A.self x)).val

theorem move_color (g : A.Product) (x : X) : A.color (A.move g x) = A.color x :=
  (A.layout.mem_fiber _ _).mp ((g (A.color x)).val (A.self x)).property

theorem move_block (g : A.Product) {i : ι} (x : A.block i) :
    A.move g x.val = ((g i).val x).val := by
  obtain ⟨x,hx⟩ := x
  have he : A.color x = i := (A.layout.mem_fiber _ _).mp hx
  subst i
  rfl

theorem move_mul (g h : A.Product) (x : X) :
    A.move (g*h) x = A.move g (A.move h x) :=
  (A.move_block g ((h (A.color x)).val (A.self x))).symm

def perm (g : A.Product) : Perm X where
  toFun := A.move g
  invFun := A.move g⁻¹
  left_inv x := by rw [← A.move_mul,inv_mul_cancel]; rfl
  right_inv x := by rw [← A.move_mul,mul_inv_cancel]; rfl

def wreath : A.Product →* Wreath Unit X where
  toFun g := ⟨1,A.perm g⟩
  map_one' := Wreath.ext rfl (Perm.ext fun _ => rfl)
  map_mul' g h := Wreath.ext (Subsingleton.elim _ _) (Perm.ext (A.move_mul g h))

theorem wreath_mem (g : A.Product) : A.wreath g ∈ A.layout.ambient := by
  refine (A.layout.ambient_iff _).mpr
    ⟨A.move_color g,fun _ => Subgroup.one_mem _,fun i _ => ?_⟩
  rw [mask,Perm.sign_ofSubtype]
  have h : (A.wreath g).outer.subtypePerm
      (p := fun x => x ∈ A.block i) (A.layout.stable_fiber (π := (A.wreath g).outer) (A.move_color g) i) = (g i).val :=
    Perm.ext fun x => Subtype.ext (A.move_block g x)
  rw [h]
  exact Perm.mem_alternatingGroup.mp (g i).property

def combine : A.Product →* A.layout.ambient := A.wreath.codRestrict _ A.wreath_mem

def restrict (i : ι) : A.layout.ambient →* alternatingGroup (A.block i) :=
  (restrictPerm ((Wreath.projection Unit X).comp A.layout.action) (A.block i)
    (fun g => A.layout.stable_fiber (A.layout.color_eq g) i)).codRestrict _ (fun g => by
      rw [Perm.mem_alternatingGroup,← Perm.sign_ofSubtype]
      exact A.layout.letter_sign g i rfl)

def factors : A.layout.ambient →* A.Product := MonoidHom.pi A.restrict

theorem factors_combine (g : A.Product) : A.factors (A.combine g) = g :=
  funext fun _ => Subtype.ext (Perm.ext fun x => Subtype.ext (A.move_block g x))

theorem combine_factors (g : A.layout.ambient) : A.combine (A.factors g) = g :=
  Subtype.ext (Wreath.ext (Subsingleton.elim _ _) (Perm.ext fun _ => rfl))

def equiv : A.Product ≃* A.layout.ambient :=
  { A.combine with
    invFun := A.factors
    left_inv := A.factors_combine
    right_inv := A.combine_factors }

theorem local_one (g : A.layout.ambient) (h : A.layout.LocalOnly g) : g = 1 :=
  Subtype.ext (Wreath.ext (Subsingleton.elim _ _) (Perm.ext fun x => h x rfl))

theorem commutes {F V C : Type*} [Field F] [AddCommGroup V] [Module F V] [Ring C]
    [Algebra F C] [Module Cᵐᵒᵖ V] [IsScalarTower F Cᵐᵒᵖ V]
    (D : Context F A.layout.ambient V C) : A.layout.LocalCommutes D := by
  intro _ _ _ g _ hg v _ _ x
  rw [A.local_one g hg,D.one,D.one]

end Letters
end GI.Position.Batches.Ordinary
