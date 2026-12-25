module

public import GITheory.LogSquared.Classical.AmbientForm

@[expose] public section

/-!
# Orthogonal inclusions along a flag

Local decompositions compose because the complement of the larger
space is fixed by every smaller group. The pairing may take values
in any additive group and need not be alternating.
-/

namespace GI.LogSquared.Classical.Twist.Data
open Multiplicative

variable {G H L : Type*} [Group G] [Group H] [Group L]
    {X Y W Z : Type} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup W] [AddCommGroup Z]

structure Inclusion (b : X →+ X →+ Z) (c : Y →+ Y →+ Z)
    (π : H → (X ≃+ X)) (δ : G → (Y ≃+ Y)) (ι : H →* G) (i : X →+ Y) : Prop where
  pair : ∀ u v, c (i u) (i v) = b u v
  action : ∀ g u, δ (ι g) (i u) = i (π g u)
  split : ∀ y, ∃ u w, y = i u + w ∧ (∀ g, δ (ι g) w = w) ∧
    ∀ x, c (i x) w = 0 ∧ c w (i x) = 0

variable {b : X →+ X →+ Z} {c : Y →+ Y →+ Z} {d : W →+ W →+ Z}
    {π : H → (X ≃+ X)} {δ : G → (Y ≃+ Y)} {α : L → (W ≃+ W)}
    {ι : H →* G} {κ : L →* H} {i : X →+ Y} {k : W →+ X}

theorem Inclusion.refl (b : X →+ X →+ Z) (π : H → (X ≃+ X)) :
    Inclusion b b π π (MonoidHom.id H) (AddMonoidHom.id X) := by
  refine ⟨fun _ _ => rfl,fun _ _ => rfl,fun x => ⟨x,0,?_⟩⟩
  simp

theorem Inclusion.comp (h : Inclusion b c π δ ι i) (e : Inclusion d b α π κ k) :
    Inclusion d c α δ (ι.comp κ) (i.comp k) := by
  constructor
  · intro u v
    rw [AddMonoidHom.comp_apply,AddMonoidHom.comp_apply,h.pair,e.pair]
  · intro g u
    rw [MonoidHom.comp_apply,AddMonoidHom.comp_apply,AddMonoidHom.comp_apply,h.action,e.action]
  intro y
  obtain ⟨x,w,rfl,hw,ow⟩ := h.split y
  obtain ⟨u,v,rfl,hv,ov⟩ := e.split x
  refine ⟨u,i v + w,?_,?_,?_⟩
  · rw [AddMonoidHom.comp_apply,map_add,add_assoc]
  · intro g
    rw [MonoidHom.comp_apply,map_add,h.action,hv,hw]
  intro z
  rw [AddMonoidHom.comp_apply,map_add c,AddMonoidHom.add_apply,map_add,h.pair,h.pair,
    (ov z).1,(ov z).2,(ow (k z)).1,(ow (k z)).2,add_zero]
  exact ⟨rfl,rfl⟩

def Inclusion.ambient {k' : W →+ Y} {P : Parameters κ W Z}
    (h : Inclusion P.c c P.shift δ (ι.comp κ) k')
    (hit : ∀ y : Y, y ≠ 0 → ∃ v, ofAdd (c v y - c y v) = P.test)
    (inv : ∀ g y z, c (δ g y) (δ g z) = c y z) :
    AmbientForm ι P k' δ := ⟨c,hit,inv,h.pair,h.action,h.split⟩

end GI.LogSquared.Classical.Twist.Data
