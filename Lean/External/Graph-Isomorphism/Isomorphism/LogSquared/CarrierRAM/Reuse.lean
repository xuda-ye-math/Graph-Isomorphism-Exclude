module

public import Isomorphism.LogSquared.CarrierRAM.Path

@[expose] public section

/-! # Only the attachment representation is enlarged -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.VectorEntry.Carrier
open GI.Bound GI.Tasks GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
open Track
variable {d e : ℕ} {j : Internal d} {R : Frame j}

/-- No tariff from this carrier is used to charge a computation. -/
def shape (e : ℕ) : Raised.Plan :=
  let z : Monomial := ⟨0,0⟩
  let p : Prices := ⟨z,z,z⟩
  ⟨0,⟨p,z,0⟩,0,z,⟨Track.Child.sizePower e,Track.Child.sizePower e⟩,0,⟨p,z,z,0⟩⟩

theorem room (j : Internal d) (e : ℕ) :
    size j e ≤ Quartic.vectorSize (shape e) j := by
  rw [size,Quartic.vectorSize,OrbitSolver.domain,Monomial.substitute_eval]
  apply Nat.pow_le_pow_left
  rw [copySize,Monomial.eval,pow_zero,one_mul]
  apply (Nat.pow_le_pow_right (lt_of_lt_of_le (by decide : 0 < 16)
    (j.min_measure.trans (Cost.room j e))) (by decide : 10 ≤ 15)).trans
  apply Nat.pow_le_pow_left
  rw [Cost.extent,mul_pow]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Scales.mk d).degree_le_P _)

def child (z : Child R e) : GI.Faithful.Ordinary.Frame.Quartic.Child R (shape e) e := by
  have h := room j e
  have h₆ := Nat.pow_le_pow_left h 6
  have h₁₂ := Nat.pow_le_pow_left h 12
  let b := z.bounded
  exact ⟨_,_,_,_,_,z.frame,z.problem,⟨b.large.trans h,b.characteristic,b.degree.trans h₆,
    b.width.trans h₆,b.points.trans h₆,b.gens.trans h₁₂⟩,
    z.roots.trans h₁₂,carried z.reached,z.localMass,z.pair⟩

def attach (z : FullAttachment R e) : Quartic.FullAttachment R (shape e) e :=
  ⟨child z.parent,z.labels,z.many,z.system,z.primitive,z.base,carried z.reached,
    z.cells,z.relations,z.short⟩

theorem gate (z : FullAttachment R e) : (attach z).gate ↔ z.gate := Iff.rfl

end GI.LogSquared.Wide.VectorEntry.Carrier
end
