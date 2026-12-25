module

public import GIReduce.Bound.Ordinary.Enlarge.Ticket

@[expose] public section

/-!
# Relating the paired enlargements to the original groups

The target records actual pairs of group elements. In particular
it retains the entire kernel of the top and point action, even
when both sides have identical images.
-/

namespace GI.Faithful.Linked.Presented.Side

open GI.Service

variable {G Q : Type} [Group G] [Group Q] {d m s k n : ℕ} {x : Presented d m s k n G Q}
    (A B : x.Side)

variable (u : Perm n)

def target : Set (G × G) :=
  {g | g.1 ∈ A.group ∧ g.2 ∈ B.group ∧ x.P.top g.1 = x.P.top g.2 ∧
    x.P.points g.1 = x.P.points g.2 * u}

def valid := A.agreement B u ∩ A.oldLeft B ∩ A.oldRight B

def forget : A.Pairs B →* (Q × Perm n) × (Q × Perm n) :=
  (A.Hull.subtype.prodMap B.Hull.subtype).comp (A.Pairs B).subtype

def image (x : Presented d m s k n G Q) := x.P.top.prod x.P.points

def both (x : Presented d m s k n G Q) := (image x).prodMap (image x)

theorem image_eq : A.forget B '' A.valid B u = both x '' A.target B u := by
  ext v
  constructor
  · rintro ⟨p,⟨⟨hp,a,ha⟩,b,hb⟩,rfl⟩
    have ea : image x a.val = (A.left B p).val := congrArg Subtype.val ha
    have eb : image x b.val = (A.right B p).val := congrArg Subtype.val hb
    refine ⟨(a.val,b.val),⟨a.property,b.property,?_,?_⟩,Prod.ext ea eb⟩
    · exact (congrArg Prod.fst ea).trans ((A.common B p).trans (congrArg Prod.fst eb).symm)
    exact (congrArg Prod.snd ea).trans (hp.trans
      (congrArg (fun t => t * u) (congrArg Prod.snd eb).symm))
  rintro ⟨⟨a,b⟩,⟨ha,hb,he,hu⟩,rfl⟩
  exact ⟨⟨(A.E.P.lift ⟨a,ha⟩,B.E.P.lift ⟨b,hb⟩),he⟩,
    ⟨⟨hu,⟨⟨a,ha⟩,rfl⟩⟩,⟨⟨b,hb⟩,rfl⟩⟩,rfl⟩

end GI.Faithful.Linked.Presented.Side
