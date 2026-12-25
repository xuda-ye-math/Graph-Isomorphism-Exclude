module

public import GITheory.Group.Height.Outer.Opposite.Derived
public import GITheory.Group.Height.Subdirect

@[expose] public section

/-!
# Height bounds without subgroup closure

Take the full inverse image of a subgroup of the outer group in the
pair stabilizer. Its two local images are subgroups of the indicated
normalizers. The subdirect product theorem then gives their maximum
as the bound for the inverse image and its quotient.
-/

namespace GI.Height.OuterBudget.Opposite

open GI.Simple Subgroup

variable {A B C : Type} [Group A] [Group B] [Group C] [Finite A] [Finite B] [Finite C]
    {i j : ℕ}

theorem at_of_coordinates (f : A →* B × C) (hi : Function.Injective f)
    (left : ∀ X : Subgroup B, At i X) (right : ∀ Y : Subgroup C, At j Y) :
    At (max i j) A := by
  let l := (MonoidHom.fst B C).comp f
  let r := (MonoidHom.snd B C).comp f
  let X : Bool → Type := fun b => cond b r.range l.range
  let _ : ∀ b, Group (X b) := Bool.rec (motive := fun b => Group (X b))
    (inferInstance : Group l.range) (inferInstance : Group r.range)
  let _ : ∀ b, Finite (X b) := Bool.rec (motive := fun b => Finite (X b))
    (inferInstance : Finite l.range) (inferInstance : Finite r.range)
  let π := Bool.rec (motive := fun b => A →* X b) l.rangeRestrict r.rangeRestrict
  apply At.subdirect π
  · intro b
    cases b with
    | false => exact l.rangeRestrict_surjective
    | true => exact r.rangeRestrict_surjective
  · intro a h
    apply hi
    rw [map_one]
    exact Prod.ext (congrArg Subtype.val (h false)) (congrArg Subtype.val (h true))
  · intro b
    cases b with
    | false => exact (left l.range).mono (le_max_left i j)
    | true => exact (right r.range).mono (le_max_right i j)

variable {G : Type} [Group G] [Finite G] {U V : Subgroup G}

theorem fits_of_local (gen : U ⊔ V = ⊤)
    (norm : ∀ a : MulAut G, ∃ t : G, MulAut.conj t * a ∈ pair U V)
    (left : ∀ X : Subgroup (localNormalizer U V), At i X)
    (right : ∀ Y : Subgroup (localNormalizer V U), At j Y) :
    Fits G (max i j) := by
  intro L
  let F := project U V
  let D := L.comap F
  have hd : At (max i j) D :=
    at_of_coordinates ((coordinates U V).comp D.subtype)
      ((coordinates_injective gen).comp D.subtype_injective) left right
  exact hd.image (F.subgroupComap L) (F.subgroupComap_surjective L (project_onto norm))

theorem low_of_local (gen : U ⊔ V = ⊤)
    (norm : ∀ a : MulAut G, ∃ t : G, MulAut.conj t * a ∈ pair U V)
    (left : ∀ X : Subgroup (localNormalizer U V), At i X)
    (right : ∀ Y : Subgroup (localNormalizer V U), At j Y)
    (cap : (max i j)^2 ≤ 256 * max (2^64) (volume G)) : Low G :=
  ⟨_,cap,fits_of_local gen norm left right⟩

end GI.Height.OuterBudget.Opposite
