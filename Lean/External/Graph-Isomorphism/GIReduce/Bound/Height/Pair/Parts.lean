module

public import GIReduce.Bound.Height.Pair.Frame

@[expose] public section

/-!
# The local groups on the two copies

Each projected group is isomorphic to the corresponding projection
of the first upper call. In particular the bounds on component
orders do not square when the degree doubles.
-/

namespace GI.Faithful.Ordinary.Frame

open GI.Faithful.Layer Function GI.Height

private theorem image_copy {A B C D E : Type} [Group A] [Group B] [Group C] [Group D] [Group E]
    (f : A →* C) (g : B →* D) (p : A →* B) (hp : Surjective p)
    (u : C →* E) (hu : Injective u) (v : D →* E) (hv : Injective v)
    (he : ∀ x, u (f x) = v (g (p x))) :
    Nonempty (f.range ≃* g.range) := by
  let q := g.rangeRestrict.comp p
  have hq : Surjective q := g.rangeRestrict_surjective.comp hp
  have hk : f.ker = q.ker := by
    ext x
    have h : q x = 1 ↔ g (p x) = 1 := ⟨fun h => congrArg Subtype.val h,fun h => Subtype.ext h⟩
    rw [MonoidHom.mem_ker,MonoidHom.mem_ker,h,← map_eq_one_iff _ hu,he,map_eq_one_iff _ hv]
  exact ⟨(QuotientGroup.quotientKerEquivRange f).symm.trans
    ((QuotientGroup.quotientMulEquivOfEq hk).trans
      (QuotientGroup.quotientKerEquivOfSurjective _ hq))⟩

variable {d : ℕ} {j : Internal d} (F : Frame j) (B : Slice j.base) (h : F.Bundled B)
    (z : GeneratorCoset F.Fiber)

def undouble (a : F.Both) : Fin F.m := Sum.elim Subtype.val Subtype.val a

theorem both_range (a : F.Both) :
    Nonempty ((F.bothFactor B h a).range ≃* (F.descended B h (F.undouble a)).range) := by
  cases a with
  | inl i =>
    exact image_copy _ (F.descended B h i) ((MonoidHom.fst _ _).comp F.kernelPair.toMonoidHom)
      (fun x => ⟨F.kernelPair.symm (x,1),congrArg Prod.fst (F.kernelPair.apply_symm_apply _)⟩)
      _ (F.readQuotient_injective B h.inside) (MonoidHom.inl _ _)
      (fun _ _ e => congrArg Prod.fst e) (F.bothFactor_left B h i)
  | inr i =>
    exact image_copy _ (F.descended B h i) ((MonoidHom.snd _ _).comp F.kernelPair.toMonoidHom)
      (fun x => ⟨F.kernelPair.symm (1,x),congrArg Prod.snd (F.kernelPair.apply_symm_apply _)⟩)
      _ (F.readQuotient_injective B h.inside) (MonoidHom.inr _ _)
      (fun _ _ e => congrArg Prod.snd e) (F.bothFactor_right B h i)

theorem paired_part (a : Fin (F.pairedFrame B h z).m) :
    Nonempty ((F.pairedFrame B h z).Part a ≃*
      (F.upperFrame B h).Part (F.undouble (F.numbering.symm a))) :=
  F.both_range B h _

theorem paired_local (a : Fin (F.pairedFrame B h z).m) :
    (F.pairedFrame B h z).localLog a = (F.upperFrame B h).localLog
      (F.undouble (F.numbering.symm a)) := by
  obtain ⟨e⟩ := F.paired_part B h z a
  exact congrArg (Nat.clog 2) (Nat.card_congr e.toEquiv)

theorem paired_maxLog : (F.pairedFrame B h z).maxLog ≤ F.maxLog := by
  apply Finset.sup_le
  intro a _
  rw [F.paired_local]
  exact (F.upper_local B h _).trans (F.local_le _)

end GI.Faithful.Ordinary.Frame
