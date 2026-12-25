module

public import GIReduce.Abelian.Preliminary.Quartic.GeneralCenters.Exact
public import GIReduce.Abelian.Preliminary.Quartic.Centers.Test

@[expose] public section

/-!
# The numbered double test

A live split test consists of two cosets in the common-top fiber.
Its right list already ends with the generators of both residual
kernels. These facts hold even after an incorrect matching answer.
-/

namespace GI.Abelian.Preliminary.GeneralCenters

open GI.Faithful GI.FiniteAlgebra.Transport Subgroup

variable {n t : ℕ} {H : Subgroup (Perm n)} {G : Type} [Group G]
    (q : H →* G) (Z : Subgroup G) [Z.Normal]
    {Q : Subgroup (Perm t)} {I : Type} (C : Cover.Chart H Q I n)
    (W : List H) (hw : listGroup W = Z.comap q)

def encode (p : GeneratorCoset (H × H)) : GeneratorCoset (Paired.carrier q Z) :=
  ⟨Paired.pack q Z C W hw p.generators,Paired.enter q Z C W hw p.rep⟩

theorem encode_exact (p : GeneratorCoset (H × H)) (ha : Stage.Aligned q Z p) :
    Paired.read q Z '' (encode q Z C W hw p).solutions = p.solutions :=
  Centers.read_left q Z C W hw [] p ha

variable (L : List H) (y : Test (H × H))

structure Ready : Prop where
  left : Stage.Aligned q Z y.left
  right : Stage.Aligned q Z y.right
  full : ∃ s, y.right.generators = s ++ productGenerators L L

def test : Test (Paired.carrier q Z) :=
  ⟨encode q Z C W hw y.left,encode q Z C W hw y.right⟩

theorem packed_full (r : Ready q Z L y) :
    listGroup (Paired.pack q Z C W hw (productGenerators L L)) ≤
      listGroup (test q Z C W hw y).right.generators := by
  obtain ⟨s,hs⟩ := r.full
  change _ ≤ listGroup (Paired.pack q Z C W hw y.right.generators)
  rw [hs,Paired.pack,Paired.pack,List.map_append,listGroup_append]
  exact le_sup_right

theorem decode (r : Ready q Z L y) (a : Option (GeneratorCoset (Paired.carrier q Z)))
    (ha : (test q Z C W hw y).Correct a) :
    y.Correct (a.map (GeneratorCoset.project (Paired.read q Z))) := by
  have he : answers (a.map (GeneratorCoset.project (Paired.read q Z))) =
      Paired.read q Z '' answers a := by
    cases a with
    | none => exact (Set.image_empty _).symm
    | some b => exact b.project_correct _
  rw [Test.Correct,he,ha,Test.target,Set.image_inter (Paired.read_injective q Z),test]
  exact congrArg₂ (· ∩ ·) (encode_exact q Z C W hw _ r.left) (encode_exact q Z C W hw _ r.right)

theorem ready (π : G →* Q) (ht : C.top = π.comp q)
    (N B : List H) (hL : listGroup L ≤ C.top.ker) (hb : listGroup B = ⊤)
    (z : Test H) (s : ∀ r : Stage H H (H × H), r.Reply)
    (hy : .ordinary y ∈ (Split.dialogue C.top N L B H.subtype H.subtype_injective
      z.left z.right).requests s) : Ready q π.ker L y := by
  have live := Split.ordinary_live C.top N L B H.subtype H.subtype_injective
    z.left z.right s hL hb y hy
  have align (p : GeneratorCoset (H × H))
      (hp : p.solutions ⊆ (equalPairs C.top C.top : Set (H × H))) : Stage.Aligned q π.ker p := by
    intro x hx
    have he := (mem_equalPairs _ _ _).mp (hp hx)
    rw [ht] at he
    rw [MonoidHom.mem_ker,map_mul,map_inv,mul_inv_eq_one]
    exact he
  refine ⟨align _ live.1,align _ live.2,?_⟩
  obtain ⟨p,_,rfl,_⟩ := Split.ordinary_visited C.top N L B H.subtype H.subtype_injective
    z.left z.right s y hy
  exact ⟨p.generators,rfl⟩

end GI.Abelian.Preliminary.GeneralCenters
