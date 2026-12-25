module

public import GIReduce.LogSquared.Positions.TreeCutTopFactor

@[expose] public section

/-!
# An element of the kernel can be copied to one block alone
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

variable (σ : G → correctedGroup M) (hσ : Function.RightInverse σ (forgetCorrection M))
    (raw : ∀ i, X i → G → X i)
    (rep : ∀ i v g, readFactor M o P i ((correctedAction M).act v (σ g)) =
      raw i (readFactor M o P i v) g)
    (s : ∀ i, X i → bandFibre M) (hs : ∀ i, Function.RightInverse (s i) (readFactor M o P i))

local notation "T₁" => factorAction M π o P L mul σ hσ raw rep s hs
variable [Module.Finite F A] [DecidableEq I]

omit [Module.Finite F A] [DecidableEq I] in
theorem factor_rep (i : I) (x : X i) (g : G) : (T₁ i).act x (σ g) = raw i x g := by
  change readFactor M o P i ((correctedAction M).act (s i x) (σ g)) = _
  rw [rep,hs i x]

omit [Module.Finite F A] [DecidableEq I] in
theorem factor_project (k : correctedGroup M) (hk : k ∈ (forgetCorrection M).ker) (i : I) :
    ∃ a : (B i)ˣ, a.val - 1 ∈ Ideal.map (componentMap π i) (allowed M) ∧
      ∀ x, (T₁ i).act x k = L i a.val x := by
  obtain ⟨a,ha,e⟩ := factor_kernel M π o P L mul k hk
  refine ⟨Units.map (componentMap π i).toMonoidHom a,?_,fun x => ?_⟩
  · change componentMap π i a.val - 1 ∈ _
    rw [← map_one (componentMap π i),← map_sub]
    exact Ideal.mem_map_of_mem _ ha
  change readFactor M o P i ((correctedAction M).act (s i x) k) = L i (π a.val i) x
  rw [e,hs i x]

include onto rad in
theorem factor_extend (i : I) (v : (B i)ˣ)
    (hv : v.val - 1 ∈ Ideal.map (componentMap π i) (allowed M)) :
    ∃ k ∈ (forgetCorrection M).ker, (∀ x, (T₁ i).act x k = L i v.val x) ∧
      ∀ j, j ≠ i → ∀ x, (T₁ j).act x k = x := by
  obtain ⟨k,hk,he,hf⟩ := factor_lift M π onto rad o P L mul i v hv
  refine ⟨k,hk,fun x => ?_,fun j hj x => ?_⟩
  · change readFactor M o P i ((correctedAction M).act (s i x) k) = _
    rw [he,hs i x]
  exact (hf j hj (s j x)).trans (hs j x)

include onto rad in
theorem isolate_factor (i : I) (h : correctedGroup M) (hh : h ∈ (forgetCorrection M).ker) :
    ∃ k ∈ (forgetCorrection M).ker, (∀ x, (T₁ i).act x k = (T₁ i).act x h) ∧
      ∀ j, j ≠ i → ∀ x, (T₁ j).act x k = x := by
  obtain ⟨a,ha,he⟩ := factor_project M π o P L mul σ hσ raw rep s hs h hh i
  obtain ⟨k,hk,e,f⟩ := factor_extend M π onto rad o P L mul σ hσ raw rep s hs i a ha
  exact ⟨k,hk,fun x => (e x).trans (he x).symm,f⟩

end Cut

end Mixed
end GI.LogSquared.Positions
end

