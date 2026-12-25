module

public import GITheory.Group.Semisimple.SmallLinear
public import GITheory.Group.Symplectic.Matrix

@[expose] public section

/-!
# Restriction of scalars inside a large special linear subgroup

A special linear subgroup of even degree `2k` contains SL₂ over an
extension of degree `k`. A single low-rank root of the special linear
subgroup is enough for the automorphism bound.
-/

namespace GI.ClassicalGroup

open Matrix
open scoped MatrixGroups

variable {F G T V : Type*} [Field F] [Group G] [Group T]
  [AddCommGroup V] [Module F V] {k m r : ℕ}

def includeSp (F : Type*) [Field F] (k : ℕ) :
    symplecticGroup (Fin k) F →* SpecialLinearGroup (Fin k ⊕ Fin k) F :=
  MonoidHom.mk' (fun g => ⟨g.val,SymplecticGroup.det_eq_one g.property⟩)
    (fun _ _ => Subtype.ext rfl)

theorem includeSp_injective : Function.Injective (includeSp F k) :=
  fun _ _ he => Subtype.ext (congrArg (fun z : SpecialLinearGroup (Fin k ⊕ Fin k) F => z.val) he)

theorem extension (F : Type*) [Field F] [Finite F] (k : ℕ) [NeZero k] :
    ∃ (E : Type) (_ : Field E) (_ : Finite E)
      (p : SL(2,E) →* SpecialLinearGroup (Fin k ⊕ Fin k) F),
      Function.Injective p ∧ Nat.card E = Nat.card F ^ k := by
  let p := ringChar F
  let : CharP F p := ringChar.charP _
  let : NeZero p := ⟨CharP.char_ne_zero_of_finite F _⟩
  let : Fact p.Prime := CharP.char_is_prime_of_pos F p
  let E := FiniteField.Extension F p k
  let b := Module.finBasisOfFinrankEq F E (FiniteField.finrank_extension F p k)
  obtain ⟨ℓ,hl⟩ := Module.Projective.exists_dual_eq_one F (one_ne_zero (α := E))
  let w := Symplectic.matrixEquiv b hl
  exact ⟨E,inferInstance,inferInstance,(includeSp F k).comp
    (w.toMonoidHom.comp (Symplectic.includeSL ℓ)),
    includeSp_injective.comp (w.injective.comp (Symplectic.injective ℓ)),
    FiniteField.natCard_extension F p k⟩

theorem root_ne {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : SpecialLinearGroup ι F →* G) (hf : Function.Injective f)
    (q : G →* T) (hk : q.ker ≤ Subgroup.center G) {i j : ι} (hij : i ≠ j) :
    q (f (SpecialLinearGroup.transvection hij (1 : F))) ≠ 1 := by
  intro he
  apply one_ne_zero (α := F)
  apply LinearRoot.survives hij 1
  apply Subgroup.mem_center_iff.mpr
  intro y
  apply hf
  rw [map_mul,map_mul]
  exact Subgroup.mem_center_iff.mp (hk (show f _ ∈ q.ker from he)) _

theorem estimate [Finite F] [Finite V] [Finite T] [IsSimpleGroup T] [NeZero k]
    (ρ : G →* (V ≃ₗ[F] V)) (hρ : Function.Injective ρ)
    (q : G →* T) (hq : Function.Surjective q) (hk : q.ker ≤ Subgroup.center G)
    (f : SpecialLinearGroup (Fin k ⊕ Fin k) F →* G) (hf : Function.Injective f)
    (hv : Nat.card V ≤ (Nat.card F ^ k) ^ m)
    {i j : Fin k ⊕ Fin k} (hij : i ≠ j)
    (hr : Simple.LowRank ρ (f (SpecialLinearGroup.transvection hij (1 : F))) r)
    {d : ℕ} (hd : EmbedsSym d T) :
    Nat.card (MulAut T) ≤ (Scales.mk d).P ^ ((2*m)^2 * (4+2*(m*(2*r)))) := by
  obtain ⟨E,_,_,p,hp,hcard⟩ := extension F k
  let w := f.comp p
  let a := q.comp w
  have ha : a ≠ 1 := by
    intro he
    exact root_ne w (hf.comp hp) q hk (show (0 : Fin 2) ≠ 1 by decide)
      (show a _ = 1 from DFunLike.congr_fun he _)
  rw [← hcard] at hv
  obtain ⟨hc,ho⟩ := Simple.LowRank.order_class ρ hρ q hq a ha hv _
    (root_ne f hf q hk hij) le_rfl hr
  rw [pow_mul]
  exact (Simple.aut_of_class a ha (root_ne f hf q hk hij) hc).trans
    (Nat.pow_le_pow_left (ho d hd) _)

end GI.ClassicalGroup
