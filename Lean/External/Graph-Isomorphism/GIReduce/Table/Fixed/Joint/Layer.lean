module

public import GIReduce.Table.Fixed.Joint.Cells
public import GIReduce.Table.Label.ActiveOrbit

@[expose] public section

/-!
# Descending the label action to the joint image

The parent map is unchanged. A parent action can be recovered from
the new point action by reading one child in the parent. Its local
images are bounded by the original local images, and the same
restriction of letters still distinguishes the original rows.
-/

namespace GI.Tables.Fixed.Joint.Extension

open GI.Faithful GI.Tables.Label

variable {H P : Type} [Group H] [Group P] {d n m k u : ℕ}
    (E : Extension d H P) (ρ : RightAction P (Fin n))

def points : RightAction (E.joint ρ) (Fin n) :=
  RightAction.ofPerm ((E.labels ρ).group.subtype.comp (E.auxiliary ρ))

theorem points_send (x : Fin n) (g : P) : (E.points ρ).act x (E.send ρ g) = ρ.act x g :=
  ρ.inv_toPerm_apply g x

variable {ρ} {σ : RightAction P (Fin m)} (p : Layer ρ σ)

def parentAct (j : Fin m) (g : E.joint ρ) :=
  p.parent ((E.points ρ).act ((p.children j).atRow ⟨0,p.positive j⟩) g)

theorem parent_send (j : Fin m) (g : P) : E.parentAct p j (E.send ρ g) = σ.act j g := by
  rw [parentAct,E.points_send,p.respects,p.parent_at]

def parents : RightAction (E.joint ρ) (Fin m) where
  act := E.parentAct p
  act_one j := by rw [parentAct,RightAction.act_one,p.parent_at]
  act_mul := by
    intro j g h
    obtain ⟨g,rfl⟩ := E.send_onto ρ g
    obtain ⟨h,rfl⟩ := E.send_onto ρ h
    rw [← map_mul,E.parent_send,E.parent_send,E.parent_send,σ.act_mul]

def layer : Layer (E.points ρ) (E.parents p) where
  parent := p.parent
  covers := p.covers
  respects := by
    intro x g
    obtain ⟨g,rfl⟩ := E.send_onto ρ g
    rw [E.points_send,p.respects]
    exact (E.parent_send p _ _).symm

theorem local_range (j : Fin m) :
    ((E.layer p).children j).action.toPerm.range ≤ (p.children j).action.toPerm.range := by
  rintro _ ⟨⟨g,hg⟩,rfl⟩
  obtain ⟨g,rfl⟩ := E.send_onto ρ g
  have hh : g ∈ σ.stabilizer j := (E.parent_send p j g).symm.trans hg
  refine ⟨⟨g,hh⟩,?_⟩
  apply Equiv.ext
  intro i
  let a : (E.parents p).stabilizer j := ⟨E.send ρ g,hg⟩
  change (p.children j).action.act i (⟨g,hh⟩ : σ.stabilizer j)⁻¹ =
    ((E.layer p).children j).action.act i a⁻¹
  apply (p.children j).injective
  rw [(p.children j).equivariant,RightAction.comap_act]
  change ρ.act _ g⁻¹ =
    ((E.layer p).children j).atRow (((E.layer p).children j).action.act i a⁻¹)
  refine Eq.trans ?_ (((E.layer p).children j).equivariant i a⁻¹).symm
  change _ = (E.points ρ).act ((p.children j).atRow i) (E.send ρ g)⁻¹
  rw [← map_inv,E.points_send]

theorem local_order (j : Fin m) :
    Nat.card ((E.layer p).children j).action.toPerm.range ≤
      Nat.card (p.children j).action.toPerm.range :=
  Nat.card_le_card_of_injective (Subgroup.inclusion (E.local_range p j))
    (Subgroup.inclusion_injective _)

variable {p} {A : Finset (Fin n)} {τ : RightAction H (Fin k)} {i : Fin k}

def policy (mode : Active p A d u) : Active (E.layer p) A d u :=
  match mode with
  | .standard (.listed ho) => .standard (.listed (fun j => (E.local_order p j).trans (ho j)))
  | .standard (.natural hs) => .standard (.natural hs)
  | .letters short thin => .letters short thin
  | .mixed mode => .mixed (fun j => (mode j).imp_left fun h => (E.local_order p j).trans h)

def restriction (z : Restriction (τ.comap E.first) i p A d u) :
    Restriction (τ.comap (E.project ρ)) i (E.layer p) A d u where
  mode := E.policy z.mode
  positive := z.positive
  stable := by
    apply preserves_of_act
    intro g hg x hx
    obtain ⟨g,rfl⟩ := E.send_onto ρ g
    rw [E.points_send]
    exact z.stable.act_mem hx (g := g) hg
  detect := by
    intro g hg
    obtain ⟨g,rfl⟩ := E.send_onto ρ g
    apply z.detect (x := g)
    rw [ρ.mem_atPoints]
    intro x hx
    rw [← E.points_send]
    exact ((E.points ρ).mem_atPoints A _).mp hg x hx

end GI.Tables.Fixed.Joint.Extension
