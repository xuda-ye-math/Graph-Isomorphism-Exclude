module

public import GIReduce.Bound.Ordinary.TopPrincipal.Quartic.Local
public import GIReduce.Bound.Ordinary.Elementary.Coordinates.Chart
public import GIReduce.Bound.Ordinary.TopPrincipal.Fourth.Traversal
public import GITheory.Bound.Quartic.Local

@[expose] public section

/-!
# Homogeneous tables from full label stabilizers

The coefficient width and the number of positions are independent.
Only the number of positions is charged to the dimension. The table
has at most the eighth power of the native dimension many entries,
including repetitions.
-/

noncomputable section

namespace GI.Vector.Affine.Frame.Coordinate.Chart.Action

open GI.Position.Batches.Mixed Module

variable {p d ℓ k : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0} p P d} {C : Chart N} {i : Fin C.count}
    {F V : Type} [Field F] [AddCommGroup V] [Module F V]

structure LocalModel (A : C.Action i F V) (ℓ : ℕ) where
  G : Type
  [group : Group G]
  [finite : Finite G]
  [dec : DecidableEq G]
  X : Type
  [points : Fintype X]
  [decX : DecidableEq X]
  colors : Type
  [decColors : DecidableEq colors]
  layout : Layout G X colors
  localOnly : ∀ j, layout.letter j = false
  positions : 2 ^ Fintype.card X ≤ N.action.weight
  formal : A.Formal ⊤ layout ℓ

attribute [instance] LocalModel.group LocalModel.finite LocalModel.dec LocalModel.points
  LocalModel.decX LocalModel.decColors

namespace LocalModel

def budget (m ℓ k : ℕ) :=
  localRequestBound (Nat.log 2 m) ℓ + m^4 + (k+1)^30

def coefficient := (2*localScale+245)*4097

theorem budget_le {m c : ℕ} (hd : 5 ≤ d) (hm : 0 < m)
    (hℓ : ℓ ≤ c * Bound.CurrentTop.eta d) :
    budget m ℓ k ≤ Quartic.workScale d ^ (coefficient * (64*c^3)) * m^coefficient +
      m^4 + (k+1)^30 :=
  Nat.add_le_add_right (Nat.add_le_add_right
    (Quartic.local_cost hd (Nat.pow_log_le_self 2 hm.ne') hℓ coefficient) _) _

variable {A : C.Action i F V} (D : A.LocalModel ℓ)

theorem width : Nat.card D.layout.Point ≤ Nat.log 2 N.action.weight * 2^ℓ :=
  D.formal.pointBound.trans (Nat.mul_le_mul_right _ (Nat.le_log_of_pow_le (by decide) D.positions))

variable [DecidableEq P] [DecidableEq F] [Finite F]
    [Algebra (ZMod p) F] (e : Basis (Fin k) (ZMod p) F)
    (hl : 0 < ℓ) (hd : d.factorial ≤ 2^ℓ) (hg : GammaHat d N.G)

def entry (hn : finrank F V ≤ N.action.weight^4) (x : N.VectorPair) :
    C.Local x i (budget N.action.weight ℓ k) := by
  let z := D.formal.localEntry e hl hd hg x
  refine ⟨z.reply,z.exact,z.short,z.work,z.bound.trans ?_⟩
  rw [finrank_eq_card_basis D.formal.basis,Fintype.card_fin] at hn
  apply Nat.add_le_add_right
  apply Nat.add_le_add _ hn
  exact Nat.pow_le_pow_right (by decide)
    (Nat.mul_le_mul_left _ (Nat.add_le_add_right
      (Nat.le_log_of_pow_le (by decide) D.positions) _))

end LocalModel
end GI.Vector.Affine.Frame.Coordinate.Chart.Action

namespace GI.Vector.Coordinates.Family

open Module GI.Vector.Affine.Frame GI.Vector.Affine.Frame.Coordinate
open Chart.Action

attribute [local instance] FourthPower.spaceGroup FourthPower.spaceModule

variable {p d k ℓ : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Affine.Frame.{0,0} p P d} {F : Type} [Field F] [Algebra N.powerBase.K F]
    (A : Family (N.actionOver F)) (hk : Fintype.card A.I ≤ N.action.weight^4)

include hk in
theorem chart_limit : Fintype.card A.I ≤ N.dimension^132 := by
  have hw := N.action.weight_le.trans_eq N.dimension_eq.symm
  by_cases h : N.dimension = 0
  · have hz : N.action.weight = 0 := Nat.eq_zero_of_le_zero (hw.trans_eq h)
    simpa [h,hz] using hk
  exact hk.trans ((Nat.pow_le_pow_left hw 4).trans
    (Nat.pow_le_pow_right (Nat.pos_of_ne_zero h) (by decide)))

variable [DecidableEq P] [DecidableEq F] [Finite F] [Algebra (ZMod p) F]
    (e : Basis (Fin k) (ZMod p) F) (hl : 0 < ℓ) (hd : d.factorial ≤ 2^ℓ)
    (hg : GammaHat d N.G) (hs : N.action.Simple) (hn : 0 < N.dimension)
    (models : ∀ i, LocalModel (A.actionOver (A.chart_limit hk) i) ℓ)
    (setup : ℕ)

def localPlan : Chart.Plan N (max setup (LocalModel.budget N.action.weight ℓ k)) where
  chart := A.chartOver (A.chart_limit hk)
  setup := setup
  limit := le_max_left _ _
  localSolve x i := by
    have h := A.dimension (A.numbering i)
    rw [N.powerOver_dimension F hs hn] at h
    let z := (models i).entry e hl hd hg h x
    exact ⟨z.reply,z.exact,z.short,z.work,z.bound.trans (le_max_right _ _)⟩

def localEngine : Engine N (max setup (LocalModel.budget N.action.weight ℓ k) +
    (A.chartOver (A.chart_limit hk)).allowance) :=
  (A.localPlan hk e hl hd hg hs hn models setup).engine le_rfl

theorem localTable (x : N.VectorPair) :
    let E := A.localEngine hk e hl hd hg hs hn models setup
    (E.input x).solutions =
      {g | N.fourthAction.act g (N.power x.source) = N.power x.target} ∧
    E.calls ≤ N.action.weight^8 ∧
    E.entryWork x ≤ N.action.weight^8 *
      (max setup (LocalModel.budget N.action.weight ℓ k) + E.chart.allowance) := by
  intro E
  have hc : E.calls ≤ N.action.weight^8 := by
    rw [show 8 = 4*2 from rfl,pow_mul]
    exact Nat.pow_le_pow_left hk 2
  exact ⟨(E.solutions x).trans ((A.projectionOver (A.chart_limit hk)).matching x),
    hc,(E.entryWork_bound x).trans (Nat.mul_le_mul_right _ hc)⟩

end GI.Vector.Coordinates.Family
