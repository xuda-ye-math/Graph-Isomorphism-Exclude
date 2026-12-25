module

public import GITheory.LogSquared.Classical.Construct
public import GITheory.LogSquared.Classical.Dual

@[expose] public section

/-!
# The list on the contragredient representation

A spanning list of the input space suffices for both operations on
forms. It decides equality by evaluation and supplies the coordinate
tests for comparing their lines. No equality test on maps is input.
-/

namespace GI.LogSquared.Classical.Natural
open Matrix Module GI.FiniteAlgebra
open scoped MatrixGroups

variable {K V : Type*} [Field K] [DecidableEq K] [AddCommGroup V] [Module K V]
    {v : List V}

def formEq (hv : Spans K v) : DecidableEq (Dual K V) :=
  fun f g => if he : ∀ x ∈ v, f x = g x then
    isTrue (LinearMap.ext_on hv (fun x hx => he x hx))
  else isFalse (fun h => he (fun x _ => DFunLike.congr_fun h x))

variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Fintype F] [DecidableEq F]
    [Algebra (ZMod p) F] {n : ℕ} {J : Subgroup (MulAut PSL(n+2,F))}
    {hJ : Simple.inner PSL(n+2,F) ≤ J} {Q : ProjectiveRight K J V}
    {table : List SL(n+2,F)}

def covectors (hn : 1 ≤ n) (hs : Splits (dualAction Q) (innerMap hJ))
    (hall : ∀ g, g ∈ table) (l : Dual (ZMod p) F) (e : Unit ⊕ Ix n ≃ Fin (n+2))
    (hv : Spans K v) (forms : List (Dual K V)) (s : List J) (h : ℕ) :
    Option (Dual K V × List (Dual K V)) :=
  let _ := formEq hv
  construct hn hs hall l e forms (v.map (Dual.eval K V)) s h

theorem covectors_spec [FiniteDimensional K V] (hn : 1 ≤ n) (hp : (p : K) ≠ 0)
    (hh : 2 ≤ finrank K V) (hi : InnerIrreducible Q (innerMap hJ))
    (hs : Splits (dualAction Q) (innerMap hJ)) (hall : ∀ g, g ∈ table)
    {l : Dual (ZMod p) F} (hl : l 1 = 1) (e : Unit ⊕ Ix n ≃ Fin (n+2))
    (hv : Spans K v) {forms : List (Dual K V)} (hf : Spans K forms)
    {s : List J} (hg : listGroup s = ⊤) :
    ∃ x t, covectors hn hs hall l e hv forms s (finrank K V) = some (x,t) ∧
      x ≠ 0 ∧ Listed (dualAction Q) x ((finrank K V)^42) t ∧
      Covered (dualAction Q |>.subspaces.act (Submodule.span K {x})) ((finrank K V)^42) := by
  let _ := formEq hv
  have he := hv.image (Dual.eval K V) (bijective_dual_eval K V).2
  have hd := Subspace.dual_finrank_eq (K := K) (V := V)
  have h := construct_spec hn hp (hd.symm ▸ hh : 2 ≤ finrank K (Dual K V))
    (dual_irreducible Q _ hi) hs hall hl e hf he hg
  rw [hd] at h
  exact h

end GI.LogSquared.Classical.Natural

