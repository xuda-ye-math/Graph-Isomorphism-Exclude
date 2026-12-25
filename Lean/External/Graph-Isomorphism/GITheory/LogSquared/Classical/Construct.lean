module

public import GITheory.LogSquared.Classical.Reader
public import GITheory.LogSquared.Classical.Vector
public import GITheory.LogSquared.Classical.Compare
public import GITheory.Group.Classical.Derived

@[expose] public section

/-!
# Constructing the special linear list

The coordinate order, normalized form, two spanning lists, enumeration
of the covering group and generators of the acting group are input
data. The dimension is supplied as an integer. No section, transversal
or irreducibility argument is inspected by the algorithm.
-/

namespace GI.LogSquared.Classical.Natural
open Matrix Module GI.FiniteAlgebra
open scoped MatrixGroups

variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Fintype F] [DecidableEq F]
    [Algebra (ZMod p) F] {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [DecidableEq V] {n : ℕ} {J : Subgroup (MulAut PSL(n+2,F))}
    {hJ : Simple.inner PSL(n+2,F) ≤ J} {Q : ProjectiveRight K J V}
    {table : List SL(n+2,F)}

theorem perfect_cover (F : Type) [Field F] [Finite F] (hn : 1 ≤ n) : Group.IsPerfect SL(n+2,F) :=
  LinearRoot.perfect (Or.inl (by rw [Nat.card_fin]; omega))

def construct (hn : 1 ≤ n) (hs : Splits Q (innerMap hJ)) (hall : ∀ g, g ∈ table)
    (l : Dual (ZMod p) F) (e : Unit ⊕ Ix n ≃ Fin (n+2))
    (v : List V) (forms : List (Dual K V)) (s : List J) (h : ℕ) : Option (V × List V) :=
  let _ := perfect_cover F hn
  (vector l e (reader hs hall) v).map fun x =>
    (x,readLines Q x (search Q forms x s (h^42)))

variable [FiniteDimensional K V]

theorem construct_spec (hn : 1 ≤ n) (hp : (p : K) ≠ 0) (hh : 2 ≤ finrank K V)
    (hi : InnerIrreducible Q (innerMap hJ)) (hs : Splits Q (innerMap hJ))
    (hall : ∀ g, g ∈ table) {l : Dual (ZMod p) F} (hl : l 1 = 1)
    (e : Unit ⊕ Ix n ≃ Fin (n+2)) {v : List V} (hv : Spans K v)
    {forms : List (Dual K V)} (hf : Spans K forms) {s : List J} (hg : listGroup s = ⊤) :
    ∃ x t, construct hn hs hall l e v forms s (finrank K V) = some (x,t) ∧
      x ≠ 0 ∧ Listed Q x ((finrank K V)^42) t ∧
      Covered (Q.subspaces.act (Submodule.span K {x})) ((finrank K V)^42) := by
  classical
  have : Nontrivial V := Module.nontrivial_of_finrank_pos (R := K) (by omega)
  let _ := perfect_cover F hn
  let ρ := reader hs hall
  obtain ⟨hir,hlift⟩ := aligned_lift hi (ρ := ρ) (reader_spec hs hall)
  obtain ⟨x,hx,hne,hc⟩ := vector_spec hn hp hl e ρ hv
  have hq := (inner_index hJ).trans (outer_price hn hp ρ (not_trivial hir hh))
  have hb : (innerMap hJ).range.index * (finrank K V)^18 ≤ (finrank K V)^42 := by
    rw [show 42 = 24+18 by rfl,pow_add]
    exact Nat.mul_le_mul_right _ hq
  have cov := (outer_cover Q (innerMap hJ) ρ hlift hc).mono hb
  refine ⟨x,readLines Q x (search Q forms x s ((finrank K V)^42)),?_,hne,?_,cov⟩
  · simp only [construct,show vector l e (reader hs hall) v = some x from hx,Option.map_some]
  rw [search_eq Q hf hne]
  exact listed Q _ ρ hlift hir hne cov s hg

end GI.LogSquared.Classical.Natural

