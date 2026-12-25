module

public import GIReduce.Abelian.Preliminary.Quartic.Match.Visible.Prepare
public import GIReduce.Abelian.Preliminary.Quartic.Count.Admissible
public import GITheory.Group.Simple.Diagonal

@[expose] public section

/-!
# Counting visible projections of an accepted group

The abstract direct power is used only in the proof. Its coordinate
kernels separate the center and thus refine every simple projection
on the displayed board. Distinct displayed kernels must therefore
come from distinct coordinates.
-/

namespace GI.Abelian.Heavy.Compute.Central.Board

open GI.Simple GI.Abelian.Preliminary Subgroup Function

variable {G X K : Type} [Group G] [Fintype X] [Group K]
    (F : Board G X) {π : G →* K} {E : Subgroup K}
    (onto : Surjective π) (hA : F.A = π.ker) (hW : F.W = E.comap π)


def restrict : F.W →* E :=
  (π.comp F.W.subtype).codRestrict E fun x => mem_comap.mp (hW.le x.property)

include onto in
theorem restrict_onto : Surjective (F.restrict hW) := by
  intro y
  obtain ⟨g,hg⟩ := onto y.val
  have hw : g ∈ F.W := hW.ge (mem_comap.mpr (hg ▸ y.property))
  exact ⟨⟨g,hw⟩,Subtype.ext hg⟩

include hA in
theorem restrict_kernel (i : F.Index) : (F.restrict hW).ker ≤ (F.proj i).ker := by
  intro w hw
  apply F.factors.covers i
  rw [F.kernel_iff,hA,MonoidHom.mem_ker]
  exact congrArg Subtype.val (MonoidHom.mem_ker.mp hw)

include onto hA hW in
theorem atom_embeds {d : ℕ} (hg : GammaHat d K) (i : F.Index) : EmbedsSym d (F.Atom i) := by
  obtain ⟨p,hp⟩ := GI.Simple.descend _ (F.restrict_onto onto hW) (F.proj i) (F.restrict_kernel hA hW i)
  have hs : Surjective p := by
    intro t
    obtain ⟨w,rfl⟩ := F.factors.onto i t
    exact ⟨_,hp w⟩
  exact (GammaHat.of_surjective p hs (hg.subgroup E)).simple

variable [DecidableEq X] [DecidableEq G]
    {I T : Type} [Finite I] [Group T] [IsSimpleGroup T]

include onto hA hW in
theorem count (e : (E ⧸ center E) ≃* (I → T)) :
    Nat.card F.Index ≤ Nat.card I := by
  let f := e.toMonoidHom.comp ((QuotientGroup.mk' (center E)).comp (F.restrict hW))
  have hf : Surjective f :=
    e.surjective.comp ((QuotientGroup.mk'_surjective _).comp (F.restrict_onto onto hW))
  let c := fun i : I => (Pi.evalMonoidHom (fun _ : I => T) i).comp f
  have hc (i : I) : Surjective (c i) := by
    intro t
    obtain ⟨w,hw⟩ := hf (fun _ => t)
    exact ⟨w,congrFun hw i⟩
  have pick (a : F.Index) : ∃ i : I, (c i).ker = (F.proj a).ker := by
    have hk : (⨅ i ∈ (Set.univ : Set I), (c i).ker) ≤ (F.proj a).ker := by
      intro w hw
      have he : f w = 1 := funext fun i =>
        Subgroup.mem_iInf.mp (Subgroup.mem_iInf.mp hw i) (Set.mem_univ _)
      have hz : F.restrict hW w ∈ center E := by
        apply (QuotientGroup.eq_one_iff _).mp
        exact e.injective (he.trans (map_one e).symm)
      apply (F.inner_iff w).mp
      apply MonoidHom.mem_ker.mp
      apply F.centralizer_le hA hW
      apply mem_comap.mpr
      apply mem_centralizer_iff.mpr
      intro y hy
      exact congrArg Subtype.val (mem_center_iff.mp hz ⟨y,hy⟩)
    obtain ⟨i,_,hi⟩ := factors_kernel _ (F.factors.onto a) c _ Set.finite_univ hk
    exact ⟨i,(kernel_le_iff_eq _ (hc i) _ (F.factors.onto a)).mp hi⟩
  choose t ht using pick
  apply Nat.card_le_card_of_injective t
  intro a b hab
  exact F.factors.injective ((ht a).symm.trans ((congrArg (fun i => (c i).ker) hab).trans (ht b)))

end GI.Abelian.Heavy.Compute.Central.Board

