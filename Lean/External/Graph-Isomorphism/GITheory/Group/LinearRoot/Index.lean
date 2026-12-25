module

public import GITheory.Group.Semisimple.ClassBound
public import GITheory.Group.Symplectic.Order

@[expose] public section

/-!
# Index estimates for every nontrivial rank-one image

The kernel of any nontrivial homomorphism on SL₂ meets a root
trivially. Otherwise the torus propagates one coefficient through
all squares, and the opposite root follows by conjugation. Apply
this to the coset action of an arbitrary proper subgroup.
-/

namespace GI.LinearRoot

open Matrix
open scoped MatrixGroups

variable {E T : Type*} [Field E] [Finite E] [Group T]
theorem indexDistinct : (0 : Fin 2) ≠ 1 := by decide
local notation "u" => SpecialLinearGroup.transvection indexDistinct (F := E)

theorem power_of_ne (f : SL(2,E) →* T) (hf : f ≠ 1) : PowerScalars T E 2 := by
  apply image indexDistinct f
  intro x hx
  by_contra hn
  have hs (a : E) : f (u (a^2 * x)) = 1 := by
    by_cases ha : a = 0
    · simp [ha]
    obtain ⟨g,hg⟩ := torus indexDistinct (Units.mk0 a ha)
    have he := congrArg f (hg x)
    rw [map_mul,map_mul,hx,mul_one] at he
    exact mul_right_cancel (he.symm.trans (one_mul _).symm)
  have hall (y : E) : f (u y) = 1 := by
    obtain ⟨a,b,hab⟩ := diff_sq (y / x)
    apply mul_right_cancel (b := f (u (b^2 * x)))
    rw [one_mul,← map_mul,← add,show y + b^2*x = a^2*x by
      rw [eq_div_iff hn,sub_mul] at hab; exact eq_sub_iff_add_eq.mp hab.symm,hs,hs]
  have hop (y : E) : f (SpecialLinearGroup.transvection indexDistinct.symm y) = 1 := by
    obtain ⟨g,hg⟩ := realize E (Equiv.swap (0 : Fin 2) 1)
    obtain ⟨a,ha⟩ := hg.root indexDistinct y
    have he := congrArg f ha
    rw [map_mul,map_mul,hall,mul_one] at he
    simpa using mul_right_cancel (he.symm.trans (one_mul _).symm)
  apply hf
  apply MonoidHom.ext
  intro g
  change f g = 1
  apply SL2.transvection_induction (fun a => f a = 1) _ _ g
  · intro i j hij c
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · exact hall c
    · exact hop c
    · exact (hij rfl).elim
  · intro a b ha hb
    rw [map_mul,ha,hb,mul_one]

theorem index (U : Subgroup SL(2,E)) (hu : U ≠ ⊤) : Nat.card E ≤ 2 * U.index := by
  let p := MulAction.toPermHom SL(2,E) (SL(2,E) ⧸ U)
  have hp : p ≠ 1 := by
    intro h
    have htop : U.normalCore = ⊤ :=
      U.normalCore_eq_ker.trans (MonoidHom.ker_eq_top_iff.mpr h)
    exact hu (top_unique (htop ▸ U.normalCore_le))
  have he : EmbedsSym U.index p.range := by
    rw [U.index_eq_card]
    let w := (Finite.equivFin (SL(2,E) ⧸ U)).permCongrHom
    exact ⟨w.toMonoidHom.comp p.range.subtype,w.injective.comp Subtype.val_injective⟩
  apply he.field_size (power_of_ne p.rangeRestrict ?_) (by decide)
  intro h
  exact hp (MonoidHom.ker_eq_top_iff.mp
    (p.ker_rangeRestrict.symm.trans (MonoidHom.ker_eq_top_iff.mpr h)))

theorem index_square (U : Subgroup SL(2,E)) (hu : U ≠ ⊤) : Nat.card E ≤ U.index ^ 2 := by
  have h := index U hu
  have hi : U.index ≠ 1 := mt Subgroup.index_eq_one.mp hu
  have ho : 1 < Nat.card E := Finite.one_lt_card
  rw [pow_two]
  exact h.trans (Nat.mul_le_mul_right _ (by omega))

end GI.LinearRoot
