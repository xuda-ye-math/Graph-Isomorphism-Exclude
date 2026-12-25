module

public import GITheory.LogSquared.Classical.Pairing
public import GITheory.LogSquared.Classical.Block

@[expose] public section

/-!
# Transport inside the covector stabilizer

A pair of representations with the affine product relation suffices.
It may be obtained by restricting a full representation, or by
restricting a smaller complement to a previously constructed cell.
-/

namespace GI.LogSquared.Classical.Natural
open Matrix Multiplicative Module

variable {F ι V K : Type*} [Field F] [Fintype ι] [DecidableEq ι]
    [Field K] [AddCommGroup V] [Module K V]

structure Pair (ι F K V : Type*) [Field F] [Fintype ι] [DecidableEq ι]
    [Field K] [AddCommGroup V] [Module K V] where
  translation : Multiplicative (ι → F) →* (V ≃ₗ[K] V)
  linear : SpecialLinearGroup ι F →* (V ≃ₗ[K] V)
  transport (a : SpecialLinearGroup ι F) (v : ι → F) :
    translation (ofAdd (a • v)) * linear a = linear a * translation (ofAdd v)

namespace Pair

def ofFull (ρ : SpecialLinearGroup (Unit ⊕ ι) F →* (V ≃ₗ[K] V)) : Pair ι F K V where
  translation := ρ.comp radical
  linear := ρ.comp levi
  transport a v := by simp only [MonoidHom.comp_apply,← map_mul,commute]

variable (P : Pair ι F K V)
    {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) F]

def arrow {f g : Dual (ZMod p) (ι → F)} (a : SpecialLinearGroup ι F)
    (h : ∀ v : ι → F, g (a • v) = f v) : Arrow P.translation f g where
  move := a.toLin'.restrictScalars (ZMod p)
  transform := P.linear a
  dual := h
  intertwine v x := DFunLike.congr_fun (P.transport a v) x

variable [Fintype F] [Nontrivial ι]

theorem between {f g : Dual (ZMod p) (ι → F)} (hf : f ≠ 0) (hg : g ≠ 0) :
    Nonempty (Arrow P.translation f g) := by
  obtain ⟨a,h⟩ := dual_transitive hf hg
  exact ⟨P.arrow a h⟩

theorem drop [FiniteDimensional K V] (hp : (p : K) ≠ 0)
    {v : ι → F} {x : V} (hx : act P.translation v x ≠ x)
    {f : Dual (ZMod p) (ι → F)} (hf : f ≠ 0) :
    cell P.translation f ≠ ⊥ ∧
      Nat.card F ^ Fintype.card ι * finrank K (cell P.translation f) ≤ p * finrank K V := by
  have nz (g : Dual (ZMod p) (ι → F)) (h : g v = 1) : g ≠ 0 := by
    rintro rfl
    exact zero_ne_one h
  obtain ⟨l,hl,hm,hd⟩ := rational_drop P.translation hp hx
    (fun a b ha hb => P.between (nz a ha) (nz b hb))
  obtain ⟨A⟩ := P.between (nz l hl) hf
  rw [Nat.card_eq_fintype_card,Fintype.card_fun,← Nat.card_eq_fintype_card,
    A.restrict.finrank_eq] at hd
  refine ⟨fun h => hm (Submodule.finrank_eq_zero.mp ?_),hd⟩
  rw [A.restrict.finrank_eq]
  exact Submodule.finrank_eq_zero.mpr h

end Pair
end GI.LogSquared.Classical.Natural
