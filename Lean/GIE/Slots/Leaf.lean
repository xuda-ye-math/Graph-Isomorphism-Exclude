module

public import GIE.Slots.Projective
public import GIReduce.LogSquared.Coordinates.Coprime
public import Isomorphism.LogSquared.LeafRAM.Root

@[expose] public section

/-! # Supplying GI's actual active-slot contract for coprime modules -/

namespace GIE.Slots

open GI GI.LogSquared.Wide.Wire.LeafPlay GI.LogSquared.Coordinates.Native
open GI.Vector.Affine Module

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
  {N : Frame.{0,0} p P d}

theorem slot_index (main : GI.CFSG) (C : N.Chief) (i : C.activeSlots)
    (hp : ¬ p ∣ Nat.card N.action.left.range) :
    Simple.minIndex (C.movingType i) ≤ (C.refinement.dim (.inl i) ^ 2)^exponent := by
  let _ : CharP N.powerBase.K p :=
    charP_of_injective_algebraMap (algebraMap (ZMod p) N.powerBase.K).injective p
  have ht : (Nat.card (C.movingType i) : N.powerBase.K) ≠ 0 := by
    intro he
    exact hp (((CharP.cast_eq_zero_iff _ p _).mp he).trans (slot_dvd C i))
  have hdim : finrank N.powerBase.K (C.movingSpace i) = C.refinement.dim (.inl i) := by
    rw [Module.finrank_pi,Fintype.card_fin]
  have h := projective_index main (C.movingAction i) (C.movingFaithful i) ht
    (by rw [hdim]; exact (C.refinement_degree i).1)
  rwa [hdim] at h

theorem slots (main : GI.CFSG) (x : Root) (hp : Nat.Coprime x.p (Nat.card x.N.G)) :
    x.Slots exponent := by
  have _ : Finite x.last.child.G := Finite.of_injective _ x.last.faithful
  have he := Nat.card_congr (MonoidHom.ofInjective x.last.faithful).toEquiv
  have hd : Nat.card x.last.child.G ∣ Nat.card x.N.G := he.symm ▸
    x.last.embed.range.card_subgroup_dvd_card
  have hq := Subgroup.card_dvd_of_surjective x.last.child.action.left.rangeRestrict_surjective
  intro i
  apply slot_index main x.chief i
  intro h
  exact (Nat.Prime.coprime_iff_not_dvd (Fact.out : x.p.Prime)).mp hp
    ((h.trans hq).trans hd)

end GIE.Slots
