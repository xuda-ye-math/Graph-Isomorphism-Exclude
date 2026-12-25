module

public import GIReduce.Bound.Ordinary.TopPrincipal.Selection.Permutation.Normalizer
public import GIReduce.Bound.Ordinary.TopPrincipal.Selection.SlotSplit
public import GITheory.Table.Label.Decode

@[expose] public section

/-!
# Natural local permutations in a selected alternating slot

The local permutation image is taken in the full slot stabilizer.
The stabilizer of a coordinate is restricted afterwards. This order
ensures that the ambient image contains all inner permutations.
-/

namespace GI.Vector

open Equiv

namespace Coordinates.SlotOrbit

variable {G S : Type} [Group G] (π : G →* Perm S) (H : Subgroup G) (i : S)

def up : Fix (π.comp H.subtype) i →* Fix π i :=
  (H.subtype.comp (Fix (π.comp H.subtype) i).subtype).codRestrict _
    (fun g => g.property)

theorem up_val (g : Fix (π.comp H.subtype) i) : (up π H i g).val = g.val.val := rfl

end Coordinates.SlotOrbit

namespace Affine.Frame.Selection

variable {p d a R : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0} p P d} {K : N.NormalNode}
    {B : N.Packing K a R} (z : Selection B) (i : z.family.I)
    {Ω : Type} [Fintype Ω] [DecidableEq Ω]
    (e : z.family.T i ≃* alternatingGroup Ω) (h7 : 7 ≤ Nat.card Ω)

noncomputable def localPerm : z.slotStabilizer i →* Perm Ω :=
  (MulEquiv.ofBijective _ (GI.Alternating.conjugation_bijective h7)).symm.toMonoidHom.comp
    ((MulAut.congr e).toMonoidHom.comp (z.localAut i))

theorem localPerm_conj (g : z.slotStabilizer i) :
    (MulAut.conjNormal (z.localPerm i e h7 g) : MulAut (alternatingGroup Ω)) =
      MulAut.congr e (z.localAut i g) :=
  (MulEquiv.ofBijective _ (GI.Alternating.conjugation_bijective h7)).apply_symm_apply _

theorem localPerm_apply (g : z.slotStabilizer i) (u : z.family.T i) :
    (z.localPerm i e h7 g).altCongrHom (e u) = e (z.localAut i g u) := by
  rw [← GI.Alternating.conjugation_eq,localPerm_conj,MulAut.congr_apply,
    MulEquiv.trans_apply,e.symm_apply_apply,MulEquiv.trans_apply]

theorem localPerm_inner (u : z.family.U i) :
    z.localPerm i e h7 (Subgroup.inclusion (z.le_slotStabilizer i) u) =
      (e ((z.family.slot i).π u)).val := by
  apply (GI.Alternating.conjugation_bijective h7).injective
  rw [localPerm_conj,localAut_inner,MulAut.conjNormal_val]
  apply MulEquiv.ext
  intro x
  simp [MulAut.congr_apply,MulAut.conj_apply]

theorem alternating_le_localPerm : alternatingGroup Ω ≤ (z.localPerm i e h7).range := by
  intro x hx
  obtain ⟨u,hu⟩ := (e.surjective.comp (z.family.slot i).onto) (⟨x,hx⟩ : alternatingGroup Ω)
  exact ⟨_,(z.localPerm_inner i e h7 u).trans (congrArg Subtype.val hu)⟩

theorem localPerm_eq_one (g : z.slotStabilizer i) :
    z.localPerm i e h7 g = 1 ↔ z.localAut i g = 1 := by
  rw [← (GI.Alternating.conjugation_bijective h7).injective.eq_iff,localPerm_conj,map_one,
    map_eq_one_iff _ (MulAut.congr e).injective]

variable {n : ℕ} (e' : z.family.T i ≃* alternatingGroup (Fin n)) (hn : 7 ≤ n)

theorem localPerm_numbered (g : z.slotStabilizer i) :
    z.localPerm i e' (by rwa [Nat.card_fin]) g =
      Tables.Label.Decode.decode hn (MulAut.congr e' (z.localAut i g)) := by
  rw [← localPerm_conj (h7 := show 7 ≤ Nat.card (Fin n) by rwa [Nat.card_fin]),
    Tables.Label.Decode.decode_conj]

end Affine.Frame.Selection
end GI.Vector
