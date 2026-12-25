module

public import GIReduce.LogSquared.Positions.TreeCutTopResidue

@[expose] public section

/-!
# Lift a correction acting on one chosen block and fixing all others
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

def componentMap (i : I) := (Pi.evalRingHom B i).comp π

include onto in
theorem component_onto (i : I) : Function.Surjective (componentMap π i) :=
  (Function.surjective_eval i).comp onto

variable [DecidableEq I] (i : I)

def isolatedUnit (v : B i) (hv : IsUnit v) : (∀ j, B j)ˣ := by
  let u (j : I) : (B j)ˣ := if h : j = i then h.symm ▸ hv.unit else 1
  exact ⟨fun j => (u j).val,fun j => ((u j)⁻¹).val,funext fun j => Units.mul_inv (u j),
    funext fun j => Units.inv_mul (u j)⟩

theorem isolated_here (v : B i) (hv : IsUnit v) :
    (isolatedUnit i v hv).val i = v := by simp [isolatedUnit]

theorem isolated_away (v : B i) (hv : IsUnit v) {j : I} (hj : j ≠ i) :
    (isolatedUnit i v hv).val j = 1 := by simp [isolatedUnit,hj]

include onto in
theorem isolated_allowed (v : B i) (hv : IsUnit v)
    (hm : v - 1 ∈ Ideal.map (componentMap π i) (allowed M)) :
    (isolatedUnit i v hv).val - 1 ∈ Ideal.map π (allowed M) := by
  obtain ⟨x,hx,he⟩ :=
    (Ideal.mem_map_iff_of_surjective _ (component_onto π onto i)).mp hm
  let mask : ∀ j, B j := fun j => if j = i then 1 else 0
  have heq : (isolatedUnit i v hv).val - 1 = mask * π x := by
    ext j
    by_cases h : j = i
    · subst j
      simpa [mask,isolated_here]
        using (show π x i = v - 1 from he).symm
    simp [isolated_away i v hv h,mask,h]
  rw [heq]
  exact (Ideal.map π (allowed M)).mul_mem_left _ (Ideal.mem_map_of_mem π hx)

include onto rad in
theorem lift_isolated [Module.Finite F A] (v : (B i)ˣ)
    (hm : v.val - 1 ∈ Ideal.map (componentMap π i) (allowed M)) :
    ∃ a : Aˣ, a.val - 1 ∈ allowed M ∧ π a.val i = v.val ∧ ∀ j, j ≠ i → π a.val j = 1 := by
  obtain ⟨a,ha,he⟩ := (allowed_lift M π onto rad _).mp
    (isolated_allowed M π onto i v.val v.isUnit hm)
  exact ⟨a,ha,by rw [he,isolated_here],fun j hj => by rw [he,isolated_away _ _ _ hj]⟩

end Cut

end Mixed
end GI.LogSquared.Positions
end

