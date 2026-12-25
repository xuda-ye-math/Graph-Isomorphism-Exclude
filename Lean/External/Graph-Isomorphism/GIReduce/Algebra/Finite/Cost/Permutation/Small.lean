module

public import GIReduce.Algebra.Finite.Cost.Permutation.Transversal

@[expose] public section

/-!
# Generating a small-index subgroup by its membership procedure

Use the computed coset representatives once, with the same tests for
lookup against this list as for constructing it.
-/

namespace GI.FiniteAlgebra.PermutationProgram

open Position.Batches

variable {G X : Type*} (check : G → Plan G X Bool)

def locate [One G] (R : List G) (g : G) : Plan G X G :=
  (check g).bind fun hit =>
    if hit then .done 1
    else (search (sameCoset check g) R).bind fun r => .done (r.getD 1)

def cosetStep [One G] (R : List G) (r a : G) : Plan G X G :=
  (mul r a).bind fun g => (locate check R g).bind (remove g)

def small [One G] (s : List G) (cap : ℕ) : Plan G X (List G) :=
  (transversal check s cap).bind fun R =>
  (letters s).bind fun l => gather (fun r => collect (cosetStep check R r) l) R

def locateUnits (c k : ℕ) := k + c * compareUnits k
def smallUnits (a c k : ℕ) :=
  transversalUnits a c k + (a + c*(2*a*(1+(locateUnits c k+2))))

variable [Group G] [DecidableEq G] [DecidableEq X] (ρ : RightAction G X)
    (K : Subgroup G) (m : G → Bool) (hm : ∀ g, m g = true ↔ g ∈ K)
    {k a c : ℕ} (hc : ∀ g, Computes ρ (check g) (m g) k)

include hm hc

theorem locate_spec (R : List G) (hr : R.length ≤ c) (g : G) :
    let _ := cosetEq K m hm
    Computes ρ (locate check R g) (Sift.representative (cosets K) (QuotientGroup.mk 1) R g)
      (locateUnits c k) := by
  intro inst
  unfold locate Sift.representative locateUnits
  have he : (cosets K).act (QuotientGroup.mk 1) g = QuotientGroup.mk 1 ↔ m g = true := by
    simpa only [RightAction.act_one,inv_one,mul_one,hm] using cosets_iff K g 1
  refine (hc _).bind ?_
  simp only [he]
  split
  · exact Computes.ret _ _ _
  · exact ((search_spec (sameCoset_spec check ρ K m hm hc g) R).thenRet (·.getD 1)).relax
      (Nat.mul_le_mul_right _ hr)

theorem cosetStep_spec (R : List G) (hr : R.length ≤ c) (r t : G) :
    let _ := cosetEq K m hm
    Computes ρ (cosetStep check R r t)
      (Sift.residual (cosets K) (QuotientGroup.mk 1) R (r*t)) (1+(locateUnits c k+2)) := by
  intro inst
  refine (Computes.mul ρ _ _).bind ?_
  refine (locate_spec check ρ K m hm hc R hr _).bind ?_
  exact remove_spec ρ _ _

theorem small_spec [Finite G] (s : List G) (ha : s.length ≤ a)
    (cap : ℕ) (hcap : cap ≤ c) (hs : listGroup s = ⊤) (hi : K.index ≤ cap) :
    Computes ρ (small check s cap) (smallGenerators K m hm s cap) (smallUnits a c k) := by
  refine (transversal_spec check ρ K m hm hc s ha cap hcap).bind ?_
  refine ((letters_spec ρ s).relax ha).bind ?_
  have hl := (tails_spec K m hm s cap hs hi).1.trans hcap
  refine (gather_spec (fun r => collect_spec (cosetStep_spec check ρ K m hm hc _ hl r)
    (Sift.letters s)) _).relax ?_
  rw [Sift.letters_length]
  exact Nat.mul_le_mul hl (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ ha))

end GI.FiniteAlgebra.PermutationProgram
