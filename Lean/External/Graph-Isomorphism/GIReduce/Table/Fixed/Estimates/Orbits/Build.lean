module

public import GIReduce.Table.Fixed.Estimates.Orbits.List

@[expose] public section

/-!
# Computing candidate actions directly from the first subgroup

The list of generators of the first minimal normal subgroup determines
the finite module used by the orbit calculation. Neither the prime,
the affine chart nor a direct-sum system is supplied as input.
-/

namespace GI.Tables.Fixed.Represented.AffineScan

open GI.Affine
open scoped GI.Linear IsMulCommutative

variable {d k : ℕ}

def ofModule (x : ImageTask d k) (F : First x) [IsMulCommutative F.U]
    (p : ℕ) [Fact p.Prime] [Module (ZMod p) (Additive F.U)] : Results x := by
  have hφ : Function.Injective (RightAction.ofPerm x.P.subtype).toPerm := by
    rw [RightAction.toPerm_ofPerm]
    exact x.P.subtype_injective
  have hb : Nat.card F.U = x.b := (x.primitive.abelian_card hφ F.minimal.nontrivial).trans
    (Nat.card_fin _)
  let a : Fin x.b := ⟨0,lt_of_le_of_lt (Nat.zero_le d) x.large⟩
  let M := translations x.P.subtype a F.gens F.generated
  have hM : ∀ y, y ∈ M := translations_cover x.P.subtype a F.gens F.generated
    x.P.subtype_injective F.transitive
  let o := M.map Additive.ofMul
  have ho : ∀ y, y ∈ o := fun y => List.mem_map.mpr ⟨y.toMul,hM _,rfl⟩
  have hl : o.length ≤ x.b := by
    rw [List.length_map]
    exact (length_translations _ _ _ _).trans (Fintype.card_fin _).le
  letI hv := Fintype.ofList o ho
  have he := x.primitive.affine_formula hφ F.minimal.nontrivial p
  let σ : x.P →* (Additive F.U ≃ₗ[ZMod p] Additive F.U) := representation F.U p
  let A := chart x.P.subtype a M hM x.P.subtype_injective F.transitive p he.1
  exact listed x (K := ZMod p) (V := Additive F.U) (H := σ.range) A o ho hl ((Nat.card_congr Additive.toMul).trans hb)
    σ.rangeRestrict_surjective
    (irreducible F.U p F.minimal).range
    (by rw [Nat.card_fin] at he; exact he.2)

def build (x : ImageTask d k) (F : First x) (hf : IsMulCommutative F.U) :
    Results x := by
  have hφ : Function.Injective (RightAction.ofPerm x.P.subtype).toPerm := by
    rw [RightAction.toPerm_ofPerm]
    exact x.P.subtype_injective
  have hb : Nat.card F.U = x.b := (x.primitive.abelian_card hφ F.minimal.nontrivial).trans
    (Nat.card_fin _)
  let p := x.b.minFac
  have hp := prime_of_degree F.minimal hb
  letI hprime : Fact p.Prime := ⟨hp.1⟩
  letI hmod : Module (ZMod p) (Additive F.U) := AddCommGroup.zmodModule (by
    intro y
    apply Additive.toMul.injective
    rw [toMul_nsmul,hp.2]; rfl)
  exact ofModule x F p

end GI.Tables.Fixed.Represented.AffineScan
