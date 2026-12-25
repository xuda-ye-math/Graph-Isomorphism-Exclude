module

public import GITheory.FPT.Classification
public import GIReduce.Bound.Ordinary.TopPrincipal.Stabilize.Tariff

@[expose] public section

/-!
# One mixed branch on a homogeneous child

The position-to-slot assignment is used only to prove the price.
The executed algorithm receives the actual mixed presentation and
the original coordinate group. Its scale is adjusted uniformly for
all module dimensions.
-/

noncomputable section

namespace GI.Faithful.Ordinary.Elementary.Completion.Ticket

open GI.Bound GI.Position.Batches.Mixed GI.Vector.Source GI.Simple Module
open GI.FiniteAlgebra GI.Vector.Affine.Frame.Coordinate
open scoped IsMulCommutative GI.Faithful.Layer.Slice

def adaptiveWidth (d m : ℕ) : ℕ := 100000*(adaptive d m).r^2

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

abbrev enlarged := D.compress

include D assign hl in
theorem enlarged_degree :
    Fintype.card X ≤ (adaptive d C.child.dimension).d^10 := by
  obtain ⟨z,⟨h⟩⟩ := assign
  exact mixed_adaptive_degree x t C z (D.node 0 0 1) h hl

include assign hl in
theorem branch_tariff (main : GI.CFSG.Factors) (u : Monomial) (b : ℕ)
    (v w : V) (g : L.labels.stabilizer i) :
    ((enlarged x t C D).node v w g).tariff (adaptive d C.child.dimension)
      (u.eval (Scales.mk d).F j.measure) b ≤
      (mixedTariff u b).eval (Scales.mk d).F j.measure := by
  obtain ⟨z,⟨h⟩⟩ := assign
  exact mixed_tariff x t C z ((enlarged x t C D).node v w g) h hl main u b

variable [DecidableEq G] [Finite G] [DecidableEq E] [Finite E]
    [Algebra (ZMod (x.lower.characteristic x.upper)) E]
    (e : Basis (Fin r) (ZMod (x.lower.characteristic x.upper)) E)
    (aux : Auxiliary.Solver.{0,0} E) (main : GI.CFSG.Factors) (u : Monomial) (b : ℕ)

def lineBranch (v w : V) (g : L.labels.stabilizer i) :
    Dispatch.Result (A.test v w K g) 0 ((mixedTariff u b).eval (Scales.mk d).F j.measure) := by
  let D' := enlarged x t C D
  have hD := enlarged_degree x t C D assign hl
  let s := adaptive d C.child.dimension
  have hg := D'.gamma v w g (C.group_bound t.bounded)
  let z := D'.compute e aux v w g s (u.eval (Scales.mk d).F j.measure) b
    (hd.trans (adaptive_ge d _)) (adaptive_gamma hg) hD
    (hD.trans (adaptive_depth d _)) ((vectorLimit_pos d).trans_le (adaptive_limit _ _)) le_rfl
  exact z.relax (branch_tariff x t C D assign hl main u b v w g)

end GI.Faithful.Ordinary.Elementary.Completion.Ticket
