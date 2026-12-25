module

public import GIReduce.Bound.Ordinary.Elementary.Image
public import GIReduce.Bound.Ordinary.Elementary.Bounds
public import GIReduce.Bound.Ordinary.Elementary.Reply
public import GIReduce.Vector.Affine.Assembly.Pull

@[expose] public section

/-!
# An affine equation on a numbered quotient

The quotient is a concrete permutation image supplied with a section.
The values on the quotient are obtained by evaluating on these lifts.
The proof of silence makes the choice of each lift immaterial.
-/

namespace GI.Vector.Affine.Job

open GI.Faithful GI.FiniteAlgebra

variable {p d m s : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0} p P d}

structure Through (x : Job N) (f : N.G →* Perm m) where
  lift : f.range → N.G
  exact_lift : ∀ a, f.rangeRestrict (lift a) = a
  silent : Silent N.action x.f f.ker
  bounded : GammaHat d f.range

namespace Through

variable {x : Job N} {f : N.G →* Perm m} (t : Through x f)

theorem formula (g : N.G) :
    N.action.act (t.lift (f.rangeRestrict g)) = N.action.act g ∧
      x.f (t.lift (f.rangeRestrict g)) = x.f g :=
  x.descend_eq f t.silent (congrArg Subtype.val (t.exact_lift _))

def action : LinearRight (ZMod p) f.range N.V where
  act a := N.action.act (t.lift a)
  act_one v := by rw [← map_one f.rangeRestrict,(t.formula _).1,N.action.act_one]
  act_mul a b v := by
    obtain ⟨g,rfl⟩ := f.rangeRestrict_surjective a
    obtain ⟨u,rfl⟩ := f.rangeRestrict_surjective b
    rw [← map_mul,(t.formula _).1,(t.formula _).1,(t.formula _).1,N.action.act_mul]

def frame : Frame.{0,0} p (Fin m) d where
  G := f.range
  V := N.V
  π := RightAction.ofPerm f.range.subtype
  faithful := by rw [RightAction.toPerm_ofPerm]; exact f.range.subtype_injective
  points := List.finRange m
  full a := List.mem_finRange a
  gens := N.gens.map f.rangeRestrict
  generated := by
    rw [listGroup_map,N.generated,Subgroup.map_top,
      MonoidHom.range_eq_top.mpr f.rangeRestrict_surjective]
  action := t.action
  coords := N.coords
  bounded := GammaHat.of_surjective _ t.action.left.rangeRestrict_surjective t.bounded

def job : Job t.frame where
  f a := x.f (t.lift a)
  target := x.target
  cocycle a b := by
    obtain ⟨g,rfl⟩ := f.rangeRestrict_surjective a
    obtain ⟨u,rfl⟩ := f.rangeRestrict_surjective b
    change x.f (t.lift (f.rangeRestrict g * f.rangeRestrict u)) =
      N.action.act (t.lift (f.rangeRestrict u)) (x.f (t.lift (f.rangeRestrict g))) +
        x.f (t.lift (f.rangeRestrict u))
    rw [← map_mul,(t.formula _).2,(t.formula _).2,(t.formula _).2,(t.formula _).1,x.cocycle]

theorem simple (hs : N.action.Simple) : t.frame.action.Simple := by
  intro W hw
  apply hs W
  intro g
  rw [← (t.formula g).1]
  exact hw (f.rangeRestrict g)

theorem exact : f.rangeRestrict ⁻¹' t.job.solutions = x.solutions := by
  ext g
  exact (congrArg (· = x.target) (t.formula g).2).to_iff

theorem size (h : N.Bounds s) (hm : m ≤ s^6) : t.frame.Bounds s := by
  refine ⟨h.large,h.characteristic,?_,h.width,?_,?_⟩
  · rwa [Fintype.card_fin]
  · change (List.finRange m).length ≤ _
    rwa [List.length_finRange]
  · change (N.gens.map f.rangeRestrict).length ≤ _
    rw [List.length_map]
    exact h.gens

end Through
end GI.Vector.Affine.Job
