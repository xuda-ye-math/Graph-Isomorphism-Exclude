module

public import GIE.Backend.Refine
public import GIReduce.Vector.Affine.Frame

@[expose] public section

/-! # Faithful permutation presentation for a possibly nonfaithful vector action -/

noncomputable section

namespace GIE

open GI GI.FiniteAlgebra GI.FiniteAlgebra.Transport

structure Acting (G : Type) [Group G] (v t : ℕ) where
  embedding : G →* Equiv.Perm (Fin v)
  faithful : Function.Injective embedding
  gens : List G
  generated : listGroup gens = ⊤
  small : GammaHat t G
  degree : 5 ≤ t

namespace Acting

variable {G : Type} [Group G] {v t p : ℕ} (D : Acting G v t)

def restrict (l : List G) : Acting (listGroup l) v t where
  embedding := D.embedding.comp (listGroup l).subtype
  faithful := D.faithful.comp (listGroup l).subtype_injective
  gens := asMembers _ l rfl
  generated := asMembers_generated _ _ _
  small := D.small.subgroup _
  degree := D.degree

theorem restrict_images (l : List G) :
    (D.restrict l).gens.map (D.restrict l).embedding = l.map D.embedding := by
  change (asMembers (listGroup l) l rfl).map _ = _
  simp only [asMembers,List.map_map]
  change l.attach.map (D.embedding ∘ Subtype.val) = _
  simp [Function.comp_def]

include D in
theorem coprime (hp : Nat.Prime p) (hv : v < p) : Nat.Coprime p (Nat.card G) := by
  let := D.small.1
  have eq := Nat.card_congr (MonoidHom.ofInjective D.faithful).toEquiv
  apply hp.coprime_iff_not_dvd.mpr
  rw [eq]
  intro hd
  have h := hd.trans D.embedding.range.card_subgroup_dvd_card
  rw [Nat.card_perm,Nat.card_fin,hp.dvd_factorial] at h
  exact hv.not_ge h

variable [DecidableEq G] [Fact p.Prime]
  {V : Type} [AddCommGroup V] [Module (ZMod p) V] [Finite V]

def frame (a : LinearRight (ZMod p) G V) (c : Coordinates (ZMod p) V) :
    GI.Vector.Affine.Frame p (Fin v) t where
  G := G
  V := V
  π := RightAction.ofPerm D.embedding
  faithful := by rw [RightAction.toPerm_ofPerm]; exact D.faithful
  points := List.finRange v
  full := List.mem_finRange
  gens := D.gens
  generated := D.generated
  action := a
  coords := c
  bounded := GammaHat.of_surjective a.left.rangeRestrict a.left.rangeRestrict_surjective D.small

end Acting

end GIE
