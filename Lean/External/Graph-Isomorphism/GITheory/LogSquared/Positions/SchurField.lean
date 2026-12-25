module

public import GITheory.LogSquared.Positions.NormalDichotomy
public import GITheory.Group.Linear.Exponent

@[expose] public section

/-!
# The commuting field and its action on the original vectors
-/

noncomputable section
namespace GI.LogSquared.Positions
open GI.FiniteAlgebra Module

namespace Test
variable {E V T : Type} [Field E] [AddCommGroup V] [Module E V] [Group T]
    {J : Subgroup (V ≃ₗ[E] V)} {n : ℕ}

open GI.Linear

def scalars (J : Subgroup (V ≃ₗ[E] V)) : Subring (Module.End E V) :=
  Linear.Family.centralizer {()} (fun _ : Unit => J.subtype)

theorem scalar_iff (u : Module.End E V) :
    u ∈ scalars J ↔ ∀ g : J, op J g * u = u * op J g := by
  rw [scalars,Linear.Family.centralizer,Subring.mem_centralizer_iff]
  refine ⟨fun h g => h _ ⟨(),by simp,g,rfl⟩,?_⟩
  rintro h _ ⟨_,_,g,rfl⟩
  exact h g

theorem schur [Finite V] (hj : Linear.Irreducible J.subtype) : IsField (scalars J) := by
  have := hj.nontrivial
  have hs : Linear.Family.Simple {()} (fun _ : Unit => J.subtype) :=
    fun U hu => hj.invariant U (hu () (by simp))
  exact hs.field

theorem scalar_finite [Finite V] : Finite (scalars J) := by
  have : Finite (Module.End E V) := Finite.of_injective (fun u : Module.End E V => (u : V → V))
    (fun _ _ h => LinearMap.ext (congrFun h))
  infer_instance

theorem center_lt [Finite V] [Nontrivial V] (A : Subgroup J) (ha : A ≤ Subgroup.center J) :
    Nat.card A < Nat.card (scalars J) := by
  have := scalar_finite (J := J)
  let f : A → scalars J := fun a => ⟨op J a.val,
    (scalar_iff _).mpr fun g => by
      rw [← map_mul,← map_mul,Subgroup.mem_center_iff.mp (ha a.property) g]⟩
  let _ := Fintype.ofFinite A
  let _ := Fintype.ofFinite (scalars J)
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card]
  apply Fintype.card_lt_of_injective_not_surjective f
  · exact fun a b he => Subtype.ext (op_injective (congrArg Subtype.val he))
  intro hs
  obtain ⟨a,he⟩ := hs 0
  obtain ⟨v,hv⟩ := exists_ne (0 : V)
  exact hv (a.val.val.injective ((congrArg (fun u : scalars J => u.val v) he).trans
    (map_zero _).symm))

end Test

end GI.LogSquared.Positions
end

