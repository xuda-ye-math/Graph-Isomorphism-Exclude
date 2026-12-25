module

public import GIReduce.Auxiliary.Residue.Diagonal

@[expose] public section

/-!
# Lifting an admissible pair at a fixed group element

The target of the diagonal test is P (V u)⁻¹. In particular, u occurs
to the right of the second lift. Both returned witnesses live upstairs.
-/

noncomputable section

namespace GI.Auxiliary.Residue

open Module GI.FiniteAlgebra

variable {F M : Type*} [Field F] [Ring M] [Algebra F M]

variable {G H : Type*} [Group G] [Group H]

open Commutant

namespace Family

variable (E : Family F G M)
variable (B : Family F H M) (u : Mˣ)

variable {W : Type*} [Ring W] [Algebra F W] (π : M →ₐ[F] W) (x : G × H)

open GI.Auxiliary.Projection

def slope := π (E.lift x.1 * (B.lift x.2 * u)⁻¹).val

def includeUnit (a : E.coeffˣ) : Mˣ := Units.map E.coeff.val.toMonoidHom a

theorem diagonal_iff (a : E.coeffˣ) (b : B.coeffˣ) :
    (π.comp E.coeff.val) a.val * E.slope B u π x = (π.comp B.coeff.val) b.val ↔
      π (E.includeUnit a * E.lift x.1).val = π (B.includeUnit b * B.lift x.2 * u).val := by
  change π (E.includeUnit a).val * π _ = π (B.includeUnit b).val ↔ _
  rw [← map_mul,← Units.val_mul,← mul_assoc]
  let v := B.lift x.2 * u
  let j := Units.map π.toMonoidHom
  rw [mul_assoc (B.includeUnit b)]
  change (j (E.includeUnit a * E.lift x.1 * v⁻¹)).val = (j (B.includeUnit b)).val ↔
    (j (E.includeUnit a * E.lift x.1)).val = (j (B.includeUnit b * v)).val
  rw [← Units.ext_iff,← Units.ext_iff,map_mul j _ v⁻¹,map_inv,map_mul j _ v,mul_inv_eq_iff_eq_mul]

variable [DecidableEq F] {p k n m l : ℕ} [Fact p.Prime] [Algebra (ZMod p) F]
  (d : Basis (Fin k) (ZMod p) F) (w : Basis (Fin n) F W)
  (a : Basis (Fin m) F E.coeff) (b : Basis (Fin l) F B.coeff)

def solve : Option (Mˣ × Mˣ) :=
  (Diagonal.choose (π.comp E.coeff.val) (π.comp B.coeff.val) d w a b (E.slope B u π x)).map
    fun t => (E.includeUnit (Diagonal.first t) * E.lift x.1,
      B.includeUnit (Diagonal.second t) * B.lift x.2)

theorem solve_some {v : Mˣ × Mˣ} (h : E.solve B u π x d w a b = some v) :
    E.allows x.1 v.1 ∧ B.allows x.2 v.2 ∧ π v.1.val = π (v.2*u).val := by
  obtain ⟨t,ht,rfl⟩ := Option.map_eq_some_iff.mp h
  exact ⟨E.correct (Diagonal.first t).val.property _,B.correct (Diagonal.second t).val.property _,
    (E.diagonal_iff B u π x _ _).mp (Diagonal.chosen _ _ _ _ _ _ _ ht)⟩

theorem solve_iff [Finite M] : (E.solve B u π x d w a b).isSome ↔ E.congruent B π u x := by
  constructor
  · intro h
    obtain ⟨v,hv⟩ := Option.isSome_iff_exists.mp h
    exact ⟨v.1,v.2,E.solve_some _ _ _ _ _ _ _ _ hv⟩
  · rintro ⟨r,s,hr,hs,h⟩
    obtain ⟨t,ht,rfl⟩ := (E.iff_unit _ _).mp hr
    obtain ⟨z,hz,rfl⟩ := (B.iff_unit _ _).mp hs
    rw [solve,Option.isSome_map,Diagonal.choose_iff]
    let c := restrictUnit E.coeff t ht
    let e := restrictUnit B.coeff z hz
    exact ⟨Diagonal.both c e,(E.diagonal_iff B u π x c e).mpr h⟩

end Family

end GI.Auxiliary.Residue
