module

public import GIReduce.LogSquared.Positions.TreeCutTopKernel

@[expose] public section

/-!
# The label section and the kernel determine each corrected block action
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

include mul hσ rep in
theorem factor_formula (h : correctedGroup M) :
    ∃ a : Aˣ, ∀ i v, readFactor M o P i ((correctedAction M).act v h) =
      L i (π a.val i) (raw i (readFactor M o P i v) (forgetCorrection M h)) := by
  let g := forgetCorrection M h
  let k := (σ g)⁻¹*h
  have hk : k ∈ (forgetCorrection M).ker := by
    rw [MonoidHom.mem_ker,show k = _ from rfl,map_mul,map_inv,hσ g]
    exact inv_mul_cancel _
  obtain ⟨a,_,ha⟩ := factor_kernel M π o P L mul k hk
  refine ⟨a,fun i v => ?_⟩
  have e := ha i ((correctedAction M).act v (σ g))
  rw [← RightAction.act_mul,show σ g*k = h from mul_inv_cancel_left _ _,rep] at e
  exact e

def factorMove (i : I) (x : X i) (h : correctedGroup M) :=
  readFactor M o P i ((correctedAction M).act (s i x) h)

include mul hσ rep hs in
theorem factor_read (i : I) (v : bandFibre M) (h : correctedGroup M) :
    factorMove M o P s i (readFactor M o P i v) h =
      readFactor M o P i ((correctedAction M).act v h) := by
  obtain ⟨a,ha⟩ := factor_formula M π o P L mul σ hσ raw rep h
  rw [factorMove,ha,ha,hs i _]

def factorAction (i : I) : RightAction (correctedGroup M) (X i) where
  act := factorMove M o P s i
  act_one x := by rw [factorMove,RightAction.act_one,hs i _]
  act_mul x h k := by
    change readFactor M o P i ((correctedAction M).act (s i x) (h*k)) =
      factorMove M o P s i (readFactor M o P i ((correctedAction M).act (s i x) h)) k
    rw [factor_read M π o P L mul σ hσ raw rep s hs,RightAction.act_mul]

end Cut

end Mixed
end GI.LogSquared.Positions
end

