module

public import GIReduce.Bound.Height.Joined.Pull

@[expose] public section

/-!
# Two expanded sides of a late comparison

The working group contains both independent covers. Equality of
the two top values is imposed in the comparison itself. This keeps
the actual expansion on each side available during both pullbacks.
-/

namespace GI.Faithful.Linked.Presented.Side

open GI.Service

variable {G Q : Type} [Group G] [Group Q] {d m s k n : ℕ}
    {x : Presented d m s k n G Q} (A B : x.Side)

abbrev Product := A.projection.hull × B.projection.hull

def covers : Numbered d ((s+n)+(s+n)) (A.Product B) where
  action := productAction A.presented.permutation B.presented.permutation
  injective := productAction_injective _ _ A.presented.permutation_injective
    B.presented.permutation_injective
  gens := productGenerators A.presented.complete B.presented.complete
  generated := by erw [listGroup_product,A.presented.complete_eq,B.presented.complete_eq,
    Subgroup.top_prod_top]
  classBound := Wreath.product_class A.presented.enlargement.classBound
    B.presented.enlargement.classBound

def projectPair : A.Product B →* (Q × Perm n) × (Q × Perm n) :=
  A.projection.hull.subtype.prodMap B.projection.hull.subtype

def equality (u : Perm n) : Set (A.Product B) :=
  {p | A.projection.read p.1 = B.projection.read p.2 ∧
    A.projection.value p.1 = B.projection.value p.2 * u}

def firstRange : Set (A.Product B) := {p | p.1 ∈ A.projection.lift.range}

def secondRange : Set (A.Product B) := {p | p.2 ∈ B.projection.lift.range}

def correlated (u : Perm n) := A.equality B u ∩ A.firstRange B ∩ A.secondRange B

theorem correlated_image (u : Perm n) :
    A.projectPair B '' A.correlated B u = both x '' A.target B u := by
  ext v
  constructor
  · rintro ⟨p,⟨⟨⟨ht,hp⟩,a,ha⟩,b,hb⟩,rfl⟩
    have ea : image x a.val = p.1.val := congrArg Subtype.val ha
    have eb : image x b.val = p.2.val := congrArg Subtype.val hb
    refine ⟨(a.val,b.val),⟨a.property,b.property,?_,?_⟩,Prod.ext ea eb⟩
    · exact (congrArg Prod.fst ea).trans (ht.trans (congrArg Prod.fst eb).symm)
    exact (congrArg Prod.snd ea).trans (hp.trans
      (congrArg (fun t => t * u) (congrArg Prod.snd eb).symm))
  rintro ⟨⟨a,b⟩,⟨ha,hb,he,hu⟩,rfl⟩
  exact ⟨(A.projection.lift ⟨a,ha⟩,B.projection.lift ⟨b,hb⟩),
    ⟨⟨⟨he,hu⟩,⟨⟨a,ha⟩,rfl⟩⟩,⟨⟨b,hb⟩,rfl⟩⟩,rfl⟩

variable [Finite G]

structure Join (Φ : ℝ) where
  first : A.presented.Late Φ
  second : B.presented.Late Φ

namespace Join

variable {A B} {Φ : ℝ} (J : A.Join B Φ)

def expanded (u : Perm n) : Set (A.Product B) :=
  {p | p.1 ∈ J.first.schedule.expanded ∧ p.2 ∈ J.second.schedule.expanded ∧
    p ∈ A.equality B u}

theorem exact_set (u : Perm n) :
    J.expanded u ∩ A.firstRange B ∩ A.secondRange B = A.correlated B u := by
  ext p
  constructor
  · exact fun h => ⟨⟨h.1.1.2.2,h.1.2⟩,h.2⟩
  exact fun h => ⟨⟨⟨J.first.schedule.lift_le h.1.2,J.second.schedule.lift_le h.2,h.1.1⟩,
    h.1.2⟩,h.2⟩

end Join

end GI.Faithful.Linked.Presented.Side
