module

public import GIReduce.Bound.Height.Pair.Slots

@[expose] public section

/-!
# Computing the paired projections by single-coordinate lifts

In the product of the two denoted groups each lifted coordinate
has one nontrivial entry at most. The embedding into that product
is injective, so these lifting rules define homomorphisms on the
numbered quotient even though the original lifts need not multiply.
-/

namespace GI.Faithful.Ordinary.Frame

open GI.Faithful.Layer

variable {d : ℕ} {j : Internal d} (F : Frame j) (B : Slice j.base)
    (hB : B.group ≤ F.kernel) (h : F.Bundled B)

abbrev pairedCover (hB : B.group ≤ F.kernel) :=
  F.numberedFiber.withKernel (F.pairedMap B) _ (F.pairedRels_eq B hB)

def readQuotient (hB : B.group ≤ F.kernel) :
    (F.pairedCover B hB).denote →* B.cover.denote × B.cover.denote :=
  QuotientGroup.kerLift (F.numberedFiber.readMap (F.pairedMap B))

theorem readQuotient_injective : Function.Injective (F.readQuotient B hB) :=
  QuotientGroup.kerLift_injective _

theorem readQuotient_project (x : F.PairedGroup) :
    F.readQuotient B hB ((F.pairedCover B hB).project x) =
      (B.cover.project (F.readLeft x),B.cover.project (F.readRight x)) := rfl

def bothLift (i : F.Both) (k : F.pairedKernel) : F.pairedKernel :=
  F.kernelPair.symm (Sum.elim
    (fun a : F.occupied => (F.lift a (F.kernelPair k).1,1))
    (fun a : F.occupied => (1,F.lift a (F.kernelPair k).2)) i)

theorem bothLift_left (i : F.occupied) (k : F.pairedKernel) :
    F.kernelPair (F.bothLift (.inl i) k) = (F.lift i (F.kernelPair k).1,1) :=
  F.kernelPair.apply_symm_apply _

theorem bothLift_right (i : F.occupied) (k : F.pairedKernel) :
    F.kernelPair (F.bothLift (.inr i) k) = (1,F.lift i (F.kernelPair k).2) :=
  F.kernelPair.apply_symm_apply _

def bothValue (h : F.Bundled B) (i : F.Both) :
    F.pairedKernel →* B.cover.denote × B.cover.denote :=
  Sum.elim
    (fun a : F.occupied => (MonoidHom.inl _ _).comp
      ((F.descended B h a).comp ((MonoidHom.fst _ _).comp F.kernelPair.toMonoidHom)))
    (fun a : F.occupied => (MonoidHom.inr _ _).comp
      ((F.descended B h a).comp ((MonoidHom.snd _ _).comp F.kernelPair.toMonoidHom))) i

def onKernel (B : Slice j.base) : F.kernel →* B.cover.denote :=
  B.cover.project.comp F.kernel.subtype

theorem readQuotient_kernel (k : F.pairedKernel) :
    F.readQuotient B hB ((F.pairedCover B hB).project k.val) =
      (F.onKernel B (F.kernelPair k).1,F.onKernel B (F.kernelPair k).2) := rfl

theorem readQuotient_lift (i : F.Both) (k : F.pairedKernel) :
    F.readQuotient B h.inside ((F.pairedCover B h.inside).project (F.bothLift i k).val) =
      F.bothValue B h i k := by
  rw [F.readQuotient_kernel]
  cases i with
  | inl i =>
    rw [F.bothLift_left]
    exact Prod.ext (F.descended_value B h i _) (map_one _)
  | inr i =>
    rw [F.bothLift_right]
    exact Prod.ext (map_one _) (F.descended_value B h i _)

def bothFactor (h : F.Bundled B) (i : F.Both) :
    F.pairedKernel →* (F.pairedCover B h.inside).denote :=
  MonoidHom.mk' (fun k => (F.pairedCover B h.inside).project (F.bothLift i k).val) (by
    intro k l
    apply F.readQuotient_injective B h.inside
    rw [map_mul,F.readQuotient_lift B h,F.readQuotient_lift B h,F.readQuotient_lift B h,map_mul])

theorem readQuotient_factor (i : F.Both) (k : F.pairedKernel) :
    F.readQuotient B h.inside (F.bothFactor B h i k) = F.bothValue B h i k :=
  F.readQuotient_lift B h i k

end GI.Faithful.Ordinary.Frame

