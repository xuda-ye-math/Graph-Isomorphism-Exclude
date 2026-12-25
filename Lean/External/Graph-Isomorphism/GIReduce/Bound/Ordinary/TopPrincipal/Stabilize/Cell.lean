module

public import GITheory.FPT.Classification
public import GIReduce.Bound.Ordinary.TopPrincipal.Stabilize.Panel

@[expose] public section

/-!
# A complete label-stabilizer cell from its formal action

Each coset invokes the computed mixed procedure on its shifted
target. The lifted answers are merged and a single genuine scalar
equation removes the projective ambiguity. No recursive ordinary
requests are used in computing this cell.
-/

noncomputable section

namespace GI.Faithful.Ordinary.Elementary.Completion.Ticket

open GI.Bound GI.Position.Batches.Mixed GI.Vector.Source GI.Simple Module
open GI.FiniteAlgebra GI.Vector.Affine.Frame.Coordinate
open scoped IsMulCommutative GI.Faithful.Layer.Slice

variable {d k a R r : ℕ} {j : Internal d} {hd : 5 ≤ d} {F : Frame j}
    (x : Call F hd k) (t : Top x) (C : t.frame.Restriction)
    {B : C.child.Packing C.child.initial a R}
    {G X ι E V : Type} [Group G] [Fintype X] [DecidableEq X] [DecidableEq ι]
    [Field E] [AddCommGroup V] [Module E V]
    {L : Chart C.child} {i : Fin L.count} {A : L.Action i E V}
    {K : Subgroup (L.labels.stabilizer i)} {Y : GI.Position.Batches.Mixed.Layout G X ι}
    (D : A.Formal K Y (adaptiveWidth d C.child.dimension))
    (assign : ∃ z : GI.Vector.Affine.Frame.Selection B, Nonempty (Y.Assignment z.family.T))
    (hl : 2 ^ Fintype.card Y.LetterRow ≤ C.child.dimension ^ 128)
    (hi : K.index ≤ C.child.dimension^838)
    [DecidableEq G] [Finite G] [DecidableEq E] [Finite E]
    [Algebra (ZMod (x.lower.characteristic x.upper)) E]
    (e : Basis (Fin r) (ZMod (x.lower.characteristic x.upper)) E)
    (aux : Auxiliary.Solver.{0,0} E) (main : GI.CFSG.Factors) (u : Monomial) (b : ℕ)

def lineSolve (v w : V) : Dispatch.Result (A.lines v w) 0
    (C.child.dimension^838 * (mixedTariff u b).eval (Scales.mk d).F j.measure) :=
  A.split v w K (C.group_bound t.bounded) D.compress.member D.compress.member_iff hi
    (lineBranch x t C D assign hl e aux main u b v w)

def rawCell (q : C.child.VectorPair) : L.Local q i
    (C.child.dimension^838 * (mixedTariff u b).eval (Scales.mk d).F j.measure +
      D.n + (r+1)^30) :=
  A.entry D.basis e q (C.group_bound t.bounded)
    (lineSolve x t C D assign hl hi e aux main u b _ _)

def cellPrice (u : Monomial) (b : ℕ) : Monomial :=
  let branches := indexPrice.product (mixedTariff u b)
  let scalar := Perfect.raise (u.plus ⟨0,0⟩) 30
  panelPrice.plus ((branches.plus ⟨0,2*4⟩).plus scalar)

def overhead := panel (C.child.dimension^838) (C.child.dimension^(128+2)*2^adaptiveWidth d C.child.dimension) F.degree

variable (hr : r ≤ u.eval (Scales.mk d).F j.measure)
    (hn : finrank E V ≤ C.child.dimension^4)

omit [DecidableEq G] [Finite G] [DecidableEq E] [Finite E]
    [Algebra (ZMod (x.lower.characteristic x.upper)) E] in
include hr hn in
theorem cell_price :
    overhead x t C + (C.child.dimension^838 * (mixedTariff u b).eval (Scales.mk d).F j.measure +
      D.n + (r+1)^30) ≤ (cellPrice u b).eval (Scales.mk d).F j.measure := by
  have h₂ := (by decide : 2 ≤ 16).trans j.min_measure
  have h₁ := (Scales.mk d).F_pos
  apply le_trans _ (Monomial.plus_eval _ _ h₁ h₂)
  apply Nat.add_le_add (panel_price x t C)
  apply le_trans _ (Monomial.plus_eval _ _ h₁ h₂)
  rw [Perfect.raise_eval]
  apply Nat.add_le_add
  · apply le_trans _ (Monomial.plus_eval _ _ h₁ h₂)
    rw [Monomial.product_eval]
    apply Nat.add_le_add (Nat.mul_le_mul_right _ (index_price x t C))
    rw [Monomial.eval,pow_zero,one_mul,pow_mul]
    rw [finrank_eq_card_basis D.basis,Fintype.card_fin] at hn
    exact hn.trans (Nat.pow_le_pow_left (child_dimension x t C) _)
  apply Nat.pow_le_pow_left
  apply le_trans _ (Monomial.plus_eval _ _ h₁ h₂)
  exact Nat.add_le_add hr (by simp [Monomial.eval])

def localCell (q : C.child.VectorPair) :
    L.Local q i ((cellPrice u b).eval (Scales.mk d).F j.measure) :=
  let z := rawCell x t C D assign hl hi e aux main u b q
  ⟨z.reply,z.exact,z.short,overhead x t C + z.work,
    (Nat.add_le_add_left z.bound _).trans (cell_price x t C D u b hr hn)⟩

end GI.Faithful.Ordinary.Elementary.Completion.Ticket
