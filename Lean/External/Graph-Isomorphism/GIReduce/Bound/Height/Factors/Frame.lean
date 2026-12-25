module

public import GIReduce.Bound.Height.Factors.Transport
public import GIReduce.Bound.Height.Upper

@[expose] public section

/-!
# Effective simple factor transport in ordinary frames

Given a slot and an ambient permutation, use the two local witness
covers. Ambient conjugation supplies the cover isomorphism. The
factor transport computes the new position and the two-way
isomorphism of its simple group.
-/

namespace GI.Faithful.Ordinary.Frame

open GI.Height GI.Height.Compute Subgroup

variable {d : ℕ} {j : Internal d} (F : Frame j) (g : j.cover.group) (i : Fin F.m)

noncomputable abbrev localWitness := (F.filtration i).witness.group

theorem transported_witness :
    (F.localWitness i).map (MulAut.conjNormal g).toMonoidHom =
      F.localWitness (F.slots g i) := by
  ext k
  obtain ⟨x,rfl⟩ := (MulAut.conjNormal g : MulAut F.kernel).surjective k
  rw [Subgroup.mem_map_equiv,MulEquiv.symm_apply_apply,localWitness,
    (F.filtration i).witness_group,localWitness,(F.filtration _).witness_group,
    Subgroup.mem_comap,Subgroup.mem_comap,F.slotIso_local]
  change F.localMap i x ∈ GI.Height.terminal (F.Part i) ↔
    (F.slotIso g i) _ ∈ GI.Height.terminal (F.Part (F.slots g i))
  rw [← terminal_equiv (F.slotIso g i)]
  exact (Subgroup.mem_map_iff_mem (F.slotIso g i).injective).symm

noncomputable def witnessIso : F.localWitness i ≃* F.localWitness (F.slots g i) :=
  ((MulAut.conjNormal g).subgroupMap (F.localWitness i)).trans
    (MulEquiv.subgroupCongr (F.transported_witness g i))

noncomputable def factorProjection : F.localWitness i →* F.Part i :=
  (F.localMap i).comp (F.localWitness i).subtype

noncomputable def carrier : Carry (F.factorProjection i) (F.factorProjection (F.slots g i)) where
  map := F.witnessIso g i
  respects x := by
    change F.localMap (F.slots g i) (MulAut.conjNormal g x.val) = 1 ↔ F.localMap i x.val = 1
    rw [F.slotIso_local,map_eq_one_iff _ (F.slotIso g i).injective]

noncomputable def witnessEnumeration :=
  (F.filtration i).enumerate F.heightDomain (F.localKernel i) (F.localKernel_eq i)

noncomputable def factors : Enumeration (F.factorProjection i) (Fintype.card (Fin j.degree)) :=
  let e := F.witnessEnumeration i
  have he : (F.factorProjection i).ker = (F.filtration i).projection.ker :=
    (F.filtration i).projection_kernel.symm
  { maps := e.maps
    short := e.short
    above := fun _ hy => he.le.trans (e.above _ hy)
    distinct := e.distinct
    complete := fun q hq hk => e.complete q hq (he.ge.trans hk) }

theorem factors_bound :
    (F.factors i).maps.length ≤ Nat.log 2 (Nat.card (F.Part i)) :=
  ((F.witnessEnumeration i).count ((F.filtration i).projection_onto (F.localOnto i))).trans
    (Nat.log_mono_right (GI.Height.terminal (F.Part i)).card_le_card_group)

noncomputable def factorProduct :
    commutator (GI.Height.terminal (F.Part i)) ≃* (F.factors i).Values :=
  (F.witnessEnumeration i).product ((F.filtration i).projection_onto (F.localOnto i)) (terminal_layer _)

noncomputable def factorTransport :
    (F.factors i).Transport (F.factors (F.slots g i)) (F.carrier g i) :=
  (F.factors i).transport _ _ (F.heightDomain.restrict _) (F.filtration i).roots
    (F.filtration i).roots_eq (F.heightDomain.restrict _) (F.filtration (F.slots g i)).roots
    (F.filtration (F.slots g i)).roots_eq

end GI.Faithful.Ordinary.Frame


