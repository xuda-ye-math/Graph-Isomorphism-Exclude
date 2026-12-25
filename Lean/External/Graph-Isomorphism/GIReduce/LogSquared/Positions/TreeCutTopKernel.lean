module

public import GIReduce.LogSquared.Positions.TreeCutTopIsolate

@[expose] public section

/-!
# Pure actions on arbitrary coordinate factors of the projected band
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Cut
open Module GI.FiniteAlgebra GI.FiniteAlgebra.Transport Blocks.Sections
variable {A F G : Type} [Ring A] [Field F] [Group G] [Algebra F A]
    (M : Layer A F G)
variable {I : Type} {B : I → Type} [∀ i, Ring (B i)] (π : A →+* (∀ i, B i))
    (onto : Function.Surjective π) (rad : RingHom.ker π ≤ Ring.jacobson A)

variable [Finite F] [Finite G] (o : Origin M)
    {X : I → Type} (P : ∀ i, bandImage M → X i)
    (L : ∀ i, B i → X i → X i)
    (mul : ∀ i a v, P i (a • v) = L i (π a i) (P i v))

def readFactor (i : I) (v : bandFibre M) := P i (topRead M o v)

include mul in
theorem factor_unit (k : correctedGroup M) (a : Aˣ)
    (ha : ∀ v : bandFibre M, ((correctedAction M).act v k).val = a.val • v.val)
    (i : I) (v : bandFibre M) :
    readFactor M o P i ((correctedAction M).act v k) =
      L i (π a.val i) (readFactor M o P i v) := by
  rw [readFactor,topRead,ha,map_smul,mul]
  rfl

include mul in
theorem factor_kernel (k : correctedGroup M) (hk : k ∈ (forgetCorrection M).ker) :
    ∃ a : Aˣ, a.val - 1 ∈ allowed M ∧ ∀ i v,
      readFactor M o P i ((correctedAction M).act v k) =
        L i (π a.val i) (readFactor M o P i v) := by
  obtain ⟨a,ha,e⟩ := kernel_unit M hk
  exact ⟨a,ha,factor_unit M π o P L mul k a e⟩

omit [Finite F] [Finite G] in
include mul in
theorem factor_identity (i : I) (v : bandFibre M) :
    L i 1 (readFactor M o P i v) = readFactor M o P i v := by
  have h := mul i 1 (topRead M o v)
  rw [one_smul,map_one,Pi.one_apply] at h
  exact h.symm

variable [Module.Finite F A] [DecidableEq I]

include mul onto rad in
theorem factor_lift (i : I) (u : (B i)ˣ)
    (hu : u.val - 1 ∈ Ideal.map (componentMap π i) (allowed M)) :
    ∃ k ∈ (forgetCorrection M).ker,
      (∀ v, readFactor M o P i ((correctedAction M).act v k) =
        L i u.val (readFactor M o P i v)) ∧
      ∀ j, j ≠ i → ∀ v, readFactor M o P j ((correctedAction M).act v k) =
        readFactor M o P j v := by
  obtain ⟨a,ha,hi,hj⟩ := lift_isolated M π onto rad i u hu
  obtain ⟨k,hk,e⟩ := pure_unit M a ((allow_unit M a).mp ha)
  have he := factor_unit M π o P L mul k a e
  refine ⟨k,hk,fun v => ?_,fun j h v => ?_⟩
  · rw [he,hi]
  rw [he,hj j h,factor_identity M π o P L mul]

end Cut

end Mixed
end GI.LogSquared.Positions
end

