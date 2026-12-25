module

public import GIReduce.Vector.Affine.Factors.System

@[expose] public section

/-!
# Local affine images factor through automorphisms of simple groups

The conjugation homomorphism is needed only for the proof and
its cardinal estimate. Its kernel is contained in the kernel of
the local affine action, whose matrices are computed separately.
-/

namespace GI.Vector.Affine.Job.Seed

open GI.FiniteAlgebra Transport Service ChiefStep Subgroup Tables.Fixed

universe v
variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,v} p P d} {x : Job N} (w : x.Seed)

noncomputable def asImage (i : w.Index) : w.factor i ≃* w.image i :=
  (w.factor i).equivMapOfInjective w.S.subtype w.S.subtype_injective

instance simple_image (i : w.Index) : IsSimpleGroup (w.image i) :=
  (w.asImage i).symm.isSimpleGroup

instance perfect_image (i : w.Index) : Group.IsPerfect (w.image i) :=
  Group.IsPerfect.ofSurjective (f := (w.asImage i).toMonoidHom) (w.asImage i).surjective

theorem embeds_image (i : w.Index) : EmbedsSym d (w.image i) :=
  (GammaHat.of_surjective (w.asImage i).toMonoidHom (w.asImage i).surjective
    (w.bounded_factor i)).simple

theorem normalizes (i : w.Index) (g : w.labels.stabilizer i) :
    w.q g.val ∈ normalizer (w.image i : Set (N.G ⧸ w.B)) := by
  apply (normalizer _).inv_mem_iff.mp
  apply mem_normalizer_iff_map_conj_eq.mpr
  exact (w.map_image i g.val).symm.trans (congrArg w.image g.property)

def intoNormalizer (i : w.Index) : w.labels.stabilizer i →* normalizer (w.image i : Set (N.G ⧸ w.B)) :=
  (w.q.comp (w.labels.stabilizer i).subtype).codRestrict _ (w.normalizes i)

def conjugation (i : w.Index) : w.labels.stabilizer i →* MulAut (w.image i) :=
  (w.image i).normalizerMonoidHom.comp (w.intoNormalizer i)

theorem ker_iff (i : w.Index) (g : w.labels.stabilizer i) :
    g ∈ (w.conjugation i).ker ↔ w.q g.val ∈ Subgroup.centralizer (w.image i : Set _) := by
  change w.intoNormalizer i g ∈ (w.image i).normalizerMonoidHom.ker ↔ _
  rw [normalizerMonoidHom_ker]
  rfl

theorem kernel_comm (i : w.Index) :
    CommuteOn N.action x.f (w.lift i)
      ((w.conjugation i).ker.map (w.labels.stabilizer i).subtype) := by
  apply w.silent.commutes x.cocycle
  rintro a ha _ ⟨g,hg,rfl⟩
  exact mem_centralizer_iff.mp ((w.ker_iff i g).mp hg) _ ha

variable [DecidableEq P] (i : w.Index)

def localAction : RightAction (w.labels.stabilizer i) (w.system.Component i) :=
  (w.system.localLinear i).affine (w.system.localOffset i) (w.system.local_cocycle i x.cocycle)

variable (hs : N.action.Simple) (hn : ¬ Principal N.action x.f)

include hs hn

theorem factors_through : (w.conjugation i).ker ≤ (w.localAction i).toPerm.ker :=
  w.system.central_ker i hs x.cocycle (noFixed hs w.active) hn w.silent (w.perfect_mod i)
    (w.conjugation i) (w.kernel_comm i)

theorem local_bound :
    Nat.card (w.localAction i).toPerm.range ≤ Nat.card (MulAut (w.image i)) := by
  have h := Subgroup.index_antitone (w.factors_through i hs hn)
  rw [Subgroup.index_ker,Subgroup.index_ker] at h
  exact h.trans (w.conjugation i).range.card_le_card_group

end GI.Vector.Affine.Job.Seed
