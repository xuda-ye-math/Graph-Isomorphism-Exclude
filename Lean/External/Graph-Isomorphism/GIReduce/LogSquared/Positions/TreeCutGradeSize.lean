module

public import GIReduce.LogSquared.Positions.TreeCutNetwork

@[expose] public section

/-!
# The sum of matrix charges is bounded by the dimension before the quotient
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Cut
open Module GI.FiniteAlgebra GI.FiniteAlgebra.Transport GI.Service
variable {p : ℕ} [Fact p.Prime] {G K : Type} [Group G] [Group K]

abbrev arrayOf (b : Component p G) := Arrays b.F b.R b.W b.V

abbrev primeModule (b : Component p G) : Module (ZMod p) (arrayOf b) :=
  Module.compHom (arrayOf b) (algebraMap (ZMod p) b.F)

theorem array_prime (b : Component p G) :
    letI := primeModule b
    finrank (ZMod p) (arrayOf b) = componentSize b := by
  let := primeModule b
  let : IsScalarTower (ZMod p) b.F (arrayOf b) :=
    IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  rw [← finrank_mul_finrank (ZMod p) b.F,componentSize]
  exact congrArg _ array_rank

variable {J : Type} (b : J → Component p G) (r : List J)
    [Fintype J] [DecidableEq J] (hr : r.Nodup) (hl : ∀ i, i ∈ r)

include hr hl in
theorem blocks_prime :
    letI : ∀ i, Module (ZMod p) (arrayOf (b i)) := fun i => primeModule (b i)
    componentsCost b r = finrank (ZMod p) (∀ i, arrayOf (b i)) := by
  let : ∀ i, Module (ZMod p) (arrayOf (b i)) := fun i => primeModule (b i)
  let _ : ∀ i, Module.Finite (ZMod p) (arrayOf (b i)) := fun i => by
    let _ : IsScalarTower (ZMod p) (b i).F (arrayOf (b i)) :=
      IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
    exact FiniteDimensional.trans (ZMod p) (b i).F _
  have he : r.toFinset = Finset.univ := Finset.eq_univ_of_forall (by simpa using hl)
  rw [componentsCost,← List.sum_toFinset _ hr,he,Module.finrank_pi_fintype]
  exact Finset.sum_congr rfl fun i _ => (array_prime (b i)).symm

variable {F Z : Type} [Field F] [Algebra (ZMod p) F] [Finite F]
    [AddCommGroup Z] [Module F Z] [FiniteDimensional F Z]

include hr hl in
theorem blocks_le :
    letI : ∀ i, Module (ZMod p) (arrayOf (b i)) := fun i => primeModule (b i)
    letI : Module (ZMod p) Z := Module.compHom Z (algebraMap (ZMod p) F)
    ∀ π : Z →ₗ[ZMod p] (∀ i, arrayOf (b i)), Function.Surjective π →
    componentsCost b r ≤ finrank (ZMod p) F * finrank F Z := by
  let : ∀ i, Module (ZMod p) (arrayOf (b i)) := fun i => primeModule (b i)
  let : Module (ZMod p) Z := Module.compHom Z (algebraMap (ZMod p) F)
  let : IsScalarTower (ZMod p) F Z := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  let := FiniteDimensional.trans (ZMod p) F Z
  intro π hπ
  rw [blocks_prime b r hr hl,finrank_mul_finrank]
  exact LinearMap.finrank_le_finrank_of_surjective hπ

end Cut

end Mixed
end GI.LogSquared.Positions
end

