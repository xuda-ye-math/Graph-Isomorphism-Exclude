module

public import GIReduce.Bound.Ordinary.TopPrincipal.Alternating.Extension
public import GIReduce.Bound.Ordinary.Elementary.Coordinates.Transition
public import GIReduce.Bound.Ordinary.TopPrincipal.Formal.Descent
public import GITheory.Vector.Source.Atoms.Formal

@[expose] public section

/-!
# The induced projective actions for four fixed labels

All four quotient maps use the same lift of a permutation.
Normalizing the four identity actions also uses one common unit.
-/

noncomputable section

namespace GI.Vector.Coordinates.Alternating.Slot

open GI.FiniteAlgebra Equiv GI.Vector.Source.Atoms

variable {F V : Type} [Field F] [AddCommGroup V] [Module F V]
  {S : Slot F V} {J : Subgroup (Perm S.Ω)}

abbrev sets (A : Fin 4 → S.Label) (i : Fin 4) := (A i).val

abbrev original (A : Fin 4 → S.Label) (J : Subgroup (Perm S.Ω)) :
    stabilizer (sets A) J →* J :=
  Subgroup.inclusion (fun _ h => h.1)

namespace Extension

variable (D : S.Extension J) (A : Fin 4 → S.Label)

theorem fixes (i : Fin 4) (g : stabilizer (sets A) J) :
    D.labels.act (A i) (original A J g) = A i := by
  apply Subtype.ext
  ext x
  rw [D.labels_mem]
  exact ((mem_stabilizer _ _ _).mp g.property).2 i x

theorem carries (i : Fin 4) (g : stabilizer (sets A) J) (v : V)
    (hv : S.pieces.q (A i) v = 0) :
    S.pieces.q (A i) (D.τ.act (original A J g) v) = 0 := by
  have he := (D.transport (A i) (original A J g) v).mpr hv
  rwa [D.fixes] at he

def operator (i : Fin 4) (g : stabilizer (sets A) J) :
    S.pieces.W (A i) ≃ₗ[F] S.pieces.W (A i) := by
  have := S.dim
  have h := S.pieces.transition_onto S.pieces (D.τ.act (original A J g)) (D.carries A i g)
  exact LinearEquiv.ofBijective _
    ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mpr h,h⟩

theorem operator_eq (i : Fin 4) (g : stabilizer (sets A) J) (v : V) :
    D.operator A i g (S.pieces.q (A i) v) =
      S.pieces.q (A i) (D.τ.act (original A J g) v) :=
  S.pieces.transition_eq S.pieces _ (D.carries A i g) v

def raw (i : Fin 4) : ProjectiveRight F (stabilizer (sets A) J) (S.pieces.W (A i)) where
  act := D.operator A i
  act_mul g h := by
    obtain ⟨c,hc⟩ := D.τ.act_mul (original A J g) (original A J h)
    refine ⟨c,fun x => ?_⟩
    obtain ⟨v,rfl⟩ := S.pieces.onto (A i) x
    rw [D.operator_eq,D.operator_eq,D.operator_eq,map_mul,hc,map_smul]

def actions (i : Fin 4) : Normalized F (stabilizer (sets A) J) (S.pieces.W (A i)) :=
  Normalized.ofProjective (D.raw A i)

theorem common_factor (g : stabilizer (sets A) J) :
    ∃ c : Fˣ, ∀ i v, (D.actions A i).act g (S.pieces.q (A i) v) =
      (c : F) • S.pieces.q (A i) (D.τ.act (original A J g) v) := by
  by_cases hg : g = 1
  · subst g
    obtain ⟨c,hc⟩ := identity_scalar D.τ
    refine ⟨c⁻¹,fun i v => ?_⟩
    rw [(D.actions A i).one,map_one,hc,map_smul,← mul_smul,← Units.val_mul,
      inv_mul_cancel,Units.val_one,one_smul]
  refine ⟨1,fun i v => ?_⟩
  change Normalized.identityLift (D.raw A i) g _ = _
  rw [Normalized.identityLift,ite_eq_right hg,Units.val_one,one_smul]
  exact D.operator_eq A i g v

end Extension
end GI.Vector.Coordinates.Alternating.Slot
