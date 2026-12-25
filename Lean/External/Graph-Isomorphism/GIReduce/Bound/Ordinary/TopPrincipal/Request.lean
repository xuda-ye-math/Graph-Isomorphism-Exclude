module

public import GIReduce.Bound.Ordinary.TopPrincipal.Matrix
public import GIReduce.Table.Collect

@[expose] public section

/-!
# Homogeneous vector requests

A request consists of two nonzero vectors in the common restricted
module. The zero cases are solved before invoking the homogeneous
service. The answer of every executed call is clipped separately.
-/

namespace GI.Vector.Affine.Frame

open GI.FiniteAlgebra GI.FiniteAlgebra.Transport

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P] {N : Frame.{0,0} p P d}

structure VectorPair (N : Frame.{0,0} p P d) where
  source : N.V
  target : N.V
  left : source ≠ 0
  right : target ≠ 0

def VectorPair.solutions (q : N.VectorPair) : Set N.G :=
  {g | N.action.act g q.source = q.target}

def VectorPair.Good (q : N.VectorPair) (a : N.Raw) : Prop :=
  answers a = q.solutions ∧ ∀ z, a = some z → z.generators.length ≤ Nat.card P * Nat.card P

theorem VectorPair.positive (q : N.VectorPair) : 0 < N.dimension :=
  N.dimension_pos_iff.mpr ⟨q.source,0,q.left⟩

variable [DecidableEq P] (N)

def everything : N.Clipped where
  data := some ⟨N.domain.reduce N.gens,1⟩
  short b e := by
    obtain rfl := Option.some.inj e
    rw [Nat.card_eq_fintype_card,← sq]
    exact N.domain.reduce_bound _

theorem everything_exact : answers N.everything.data = Set.univ := by
  change RightSet (listGroup (N.domain.reduce N.gens)) 1 = _
  rw [N.domain.reduce_eq]
  exact N.all_eq

abbrev Homogeneous (α : Type) := Query (fun _ : N.VectorPair => N.Raw) α

def onePair (x y : N.V) : N.Homogeneous N.Clipped :=
  let _ := N.coords.decEq
  if hx : x = 0 then
    .done (if y = 0 then N.everything else N.reject)
  else if hy : y = 0 then .done N.reject
  else .ask ⟨x,y,hx,hy⟩ fun z => .done (N.clip z)

variable (x y : N.V) (f : N.VectorPair → N.Raw)

theorem onePair_exact (h : ∀ q ∈ (N.onePair x y).requests f, q.Good (f q)) :
    answers ((N.onePair x y).run f).data = {g | N.action.act g x = y} := by
  by_cases hx : x = 0
  · subst x
    by_cases hy : y = 0
    · subst y
      simp [onePair,Query.run,everything_exact]
    simp only [onePair,ite_eq_right hy]
    ext g
    change False ↔ N.action.act g 0 = y
    rw [map_zero]
    exact iff_of_false id (Ne.symm hy)
  by_cases hy : y = 0
  · subst y
    simp only [onePair,dite_eq_right hx]
    ext g
    change False ↔ N.action.act g x = 0
    refine iff_of_false id fun he => hx ?_
    rw [← N.action.act_one x,← mul_inv_cancel g,N.action.act_mul,he,map_zero]
  simp only [onePair,dite_eq_right hx,dite_eq_right hy] at h ⊢
  have hr := h ⟨x,y,hx,hy⟩ (List.mem_cons_self ..)
  rw [Query.run,Query.run,clip_eq _ hr.2]
  exact hr.1

theorem onePair_count : ((N.onePair x y).requests f).length ≤ 1 := by
  by_cases hx : x = 0 <;> by_cases hy : y = 0 <;>
    simp [onePair,hx,hy,Query.requests]

theorem onePair_work : (N.onePair x y).localCost f = 0 := by
  by_cases hx : x = 0 <;> by_cases hy : y = 0 <;>
    simp [onePair,hx,hy,Query.localCost]

end GI.Vector.Affine.Frame
