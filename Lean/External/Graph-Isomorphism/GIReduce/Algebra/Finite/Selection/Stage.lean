module

public import GIReduce.Algebra.Finite.Selection.Center
public import GIReduce.Algebra.Finite.Selection.Chief
public import GIReduce.Algebra.Finite.Selection.Derived

@[expose] public section

/-!
# Search invariant for the scalar subgroup and its layers

At a stage both generator lists are short, both subgroups are normal
and the scalar subgroup is the exact center of the layer in the
image. It contains the terminal derived subgroup of the cover,
which acts trivially but need not be trivial. The centralizer estimate is needed only when the algebra
inspection certifies a domain. A larger scalar subgroup resets the
layer, while adjoining a noncommuting chief section preserves the
scalar subgroup.
-/

namespace GI.FiniteAlgebra.Dispatch.Frame

open Module Solvable Subgroup
open scoped IsMulCommutative

variable {p : ℕ} [Fact p.Prime] {P : Type*} [Fintype P] {N : Frame p P}

structure Stage (N : Frame p P) where
  a : List N.G
  e : List N.G
  lenA : a.length ≤ Nat.card P * Nat.card P
  lenE : e.length ≤ Nat.card P * Nat.card P
  residual : N.residualGroup ≤ listGroup a
  normalA : (listGroup a).Normal
  normalE : (listGroup e).Normal
  layer : Layer N.imageMap (listGroup a) (listGroup e)
  charge : IsDomain (N.algebra (listGroup a)) →
    (N.central (listGroup e)).index ≤ N.dimension * ((listGroup a).relIndex (listGroup e))^14

namespace Stage

def start (hn : 0 < N.dimension) (s : List N.G)
    (hl : s.length ≤ Nat.card P * Nat.card P) (hs : (listGroup s).Normal)
    (h : listGroup s ≤ N.central (listGroup s)) (hr : N.residualGroup ≤ listGroup s) : N.Stage where
  a := s
  e := s
  lenA := hl
  lenE := hl
  residual := hr
  normalA := hs
  normalE := hs
  layer := Layer.start h
  charge hd := by
    have := N.dimension_pos_iff.mp hn
    have := N.finite_algebra (listGroup s)
    rw [Subgroup.relIndex_eq_one.mpr le_rfl,one_pow,mul_one,N.dimension_eq]
    exact initial_index (N.image_mem _) N.image_onto h

def initial [DecidableEq P] (N : Frame p P) (hn : 0 < N.dimension) : N.Stage :=
  start hn N.residualList
    (NormalList.derived_length _ _ _ N.faithful N.full _)
    (by rw [N.residualList_correct]; exact Subgroup.derivedSeries_normal _ _)
    (by
      rw [N.residualList_correct]
      intro x hx
      have he : N.imageMap x = 1 := N.residual_killed hx
      exact (commuteWith_iff _ _ _).mpr fun y _ => by rw [he,one_mul,mul_one])
    N.residualList_correct.ge

variable (X : N.Stage)

abbrev A := listGroup X.a
abbrev E := listGroup X.e
abbrev C := N.central X.E

theorem commutes : N.action.Commuting X.A := (N.commuting_iff _).mpr X.layer.abelian

theorem central_bound (hn : 0 < N.dimension) [hd : IsDomain (N.algebra X.A)] :
    X.C.index ≤ N.dimension^29 := by
  have := N.dimension_pos_iff.mp hn
  have := N.finite_algebra X.A
  have h : X.C.index ≤ N.dimension * (X.A.relIndex X.E)^14 := X.charge hd
  rw [N.dimension_eq] at h ⊢
  exact bounded_index (N.image_mem _) X.layer h

inductive Move
  | done (d : N.Decision)
  | grow (Y : N.Stage) (same : X.A = Y.A) (larger : X.E < Y.E)
  | restart (Y : N.Stage) (larger : X.A < Y.A)

def restart (hn : 0 < N.dimension) (s : List N.G)
    (hl : s.length ≤ Nat.card P * Nat.card P) (hs : (listGroup s).Normal)
    (h : listGroup s ≤ N.central (listGroup s)) (ha : X.A < listGroup s) : X.Move :=
  .restart (start hn s hl hs h (X.residual.trans ha.le)) ha

variable [DecidableEq P]

def extend (s : List N.G) [(listGroup s).Normal] (hc : listGroup s ≤ X.C)
    (M : Layer N.imageMap X.A (listGroup s)) (h : ∀ _ : X.A.Normal, ChiefStep X.A (listGroup s)) :
    X.Move := by
  have hA : X.A.Normal := X.normalA
  have hE : X.E.Normal := X.normalE
  have := hA.map N.imageMap N.image_onto
  let t := N.compact (X.e ++ s)
  have he : listGroup t = X.E ⊔ listGroup s := by rw [show t = N.compact _ from rfl,
    N.compact_eq,listGroup_append]
  have hL : Layer N.imageMap X.A (listGroup t) := he.symm ▸ X.layer.join M hc
  have hn : (listGroup t).Normal := by rw [he]; infer_instance
  have hs : X.E < listGroup t := he.symm ▸ X.layer.strict M hc (h hA).strict
  refine .grow ⟨X.a,t,X.lenA,N.compact_length _,X.residual,X.normalA,hn,hL,?_⟩ rfl hs
  intro hd
  have := N.image_solvable
  have := N.algebra_commutes X.commutes
  have hc' := X.charge hd
  rw [N.dimension_eq] at hc'
  rw [he,N.dimension_eq]
  exact next_index (N.image_mem X.A) N.image_onto X.layer M (h hA) hc hc'

end Stage
end GI.FiniteAlgebra.Dispatch.Frame
