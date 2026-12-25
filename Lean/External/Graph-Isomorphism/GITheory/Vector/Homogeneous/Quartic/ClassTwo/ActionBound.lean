module

public import GITheory.Group.Linear.AutomorphismOrder

@[expose] public section

/-!
# Automorphisms fixing the center pointwise

Only the quotient action and its group of central characters need to
be counted when the center action has already been paid for.
-/

namespace GI.Quartic

open Subgroup GI.Linear.Aut

variable {G R : Type*} [Group G] [Finite G] [CommRing R] [IsDomain R]

theorem central_action_bound (H : Subgroup (MulAut G))
    (h : H ≤ (restrict G).ker) (φ : center G →* R) (hi : Function.Injective φ) :
    Nat.card H ≤
      Nat.card (G ⧸ center G) ^ (Nat.log 2 (Nat.card (G ⧸ center G)) + 1) := by
  let q := (project G).comp H.subtype
  have hk : ∀ x : q.ker, x.val.val ∈ (pair G).ker := by
    intro x
    apply MonoidHom.mem_ker.mpr
    exact Prod.ext (MonoidHom.mem_ker.mp (h x.val.property)) (MonoidHom.mem_ker.mp x.property)
  let f : q.ker → (pair G).ker := fun x => ⟨x.val.val, hk x⟩
  have hf : Function.Injective f := fun _ _ he =>
    Subtype.ext (Subtype.ext (congrArg (fun z : (pair G).ker => z.val) he))
  have he := (Nat.card_le_card_of_injective _ hf).trans (ker_card G φ hi)
  rw [← q.ker.card_mul_index, index_ker, Nat.mul_comm, pow_succ]
  exact Nat.mul_le_mul ((card_le_card_group q.range).trans (automorphism_count _)) he

end GI.Quartic
