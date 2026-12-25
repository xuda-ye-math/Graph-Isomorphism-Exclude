module

public import GITheory.Position.Batches.Mixed.Layout
public import GIReduce.Position.Batches.Domain

@[expose] public section

/-!
# The disjoint regular domains of a mixed layout

A point stores a position and a member of its own local group.
At a letter this gives exactly one point. The distinguished identity
points alone detect every element of the ambient wreath product.
-/

namespace GI.Position.Batches.Mixed.Layout

open WreathAction

universe v
variable {G X : Type v} {ι : Type*} [Group G] [Fintype X] [DecidableEq ι]
  (A : Layout G X ι)

def Point := {p : X × G // p.2 ∈ A.locals (A.color p.1)}

def pointsEquiv : A.Point ≃ Σ x, A.locals (A.color x) :=
  Equiv.subtypeProdEquivSigmaSubtype (fun x g => g ∈ A.locals (A.color x))

instance [∀ x : X, Fintype (A.locals (A.color x))] : Fintype A.Point :=
  Fintype.ofEquiv _ A.pointsEquiv.symm

instance [DecidableEq X] [DecidableEq G] : DecidableEq A.Point :=
  inferInstanceAs (DecidableEq {p : X × G // p.2 ∈ A.locals (A.color p.1)})

theorem point_card [Finite G] :
    Nat.card A.Point = ∑ x, Nat.card (A.locals (A.color x)) := by
  rw [Nat.card_congr A.pointsEquiv,Nat.card_sigma]

theorem degree [Finite G] {t : ℕ} (h : ∀ x, Nat.card (A.locals (A.color x)) ≤ 2^t) :
    Nat.card A.Point ≤ Fintype.card X * 2^t := by
  rw [A.point_card]
  exact (Finset.sum_le_sum (fun x _ => h x)).trans (by simp)

def embed : A.Point → X × G := Subtype.val

theorem embed_injective : Function.Injective A.embed := Subtype.val_injective

variable [DecidableEq X]

def mixedAction : RightAction A.ambient A.Point where
  act p g := ⟨(domains A.action).act (A.embed p) g,by
    change (A.embed p).2 * g.val.base (A.embed p).1 ∈
      A.locals (A.color (g.val.outer⁻¹ (A.embed p).1))
    have h := A.color_eq g (g.val.outer⁻¹ (A.embed p).1)
    rw [Equiv.Perm.inv_def,Equiv.apply_symm_apply] at h
    rw [Equiv.Perm.inv_def,← h]
    exact Subgroup.mul_mem _ p.property (A.local_mem g _)⟩
  act_one p := A.embed_injective ((domains A.action).act_one (A.embed p))
  act_mul p g h := A.embed_injective ((domains A.action).act_mul (A.embed p) g h)

def identityPoint (x : X) : A.Point := ⟨(x,1),Subgroup.one_mem _⟩

theorem identityPoint_apply (x : X) (g : A.ambient) :
    A.embed (A.mixedAction.act (A.identityPoint x) g) =
      (g.val.outer⁻¹ x,g.val.base x) :=
  anchor_apply A.action x g

theorem mixed_faithful : Function.Injective A.mixedAction.toPerm := by
  intro g h he
  have hp (x : X) := congrArg (fun π : Equiv.Perm A.Point =>
    A.embed (π⁻¹ (A.identityPoint x))) he
  simp only [RightAction.inv_toPerm_apply,A.identityPoint_apply,Prod.mk.injEq] at hp
  exact Subtype.ext (Wreath.ext (funext fun x => (hp x).2)
    (inv_inj.mp (Equiv.Perm.ext fun x => (hp x).1)))

theorem mixed_idle (x : X) :
    (slots A.action).idle x = A.mixedAction.stabilizer (A.identityPoint x) := by
  ext g
  rw [regular_idle,RightAction.mem_stabilizer,RightAction.mem_stabilizer]
  exact ⟨fun h => A.embed_injective h,fun h => congrArg A.embed h⟩

variable (xs : List X) (ls : ∀ x, List (A.locals (A.color x)))

def points : List A.Point :=
  xs.flatMap fun x => (ls x).map fun g => A.pointsEquiv.symm ⟨x,g⟩

omit [DecidableEq X] in
theorem points_length :
    (A.points xs ls).length = (xs.map fun x => (ls x).length).sum := by
  simp [points,List.length_flatMap]

def domain (hx : ∀ x, x ∈ xs) (hl : ∀ x g, g ∈ ls x) : Domain A.action A.Point where
  action := A.mixedAction
  injective := A.mixed_faithful
  anchor := A.identityPoint
  exact := A.mixed_idle
  points := A.points xs ls
  complete p := by
    obtain ⟨⟨x,g⟩,rfl⟩ := A.pointsEquiv.symm.surjective p
    exact List.mem_flatMap.mpr ⟨x,hx x,List.mem_map_of_mem (hl x g)⟩

end GI.Position.Batches.Mixed.Layout
