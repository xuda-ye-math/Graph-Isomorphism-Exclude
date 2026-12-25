module

public import GIReduce.Bound.Ordinary.TopPrincipal.Quartic.Slot

@[expose] public section

/-!
# The uncompressed fourth-power table

This construction records the length of the slot rosters as setup,
and the internal request ledger for the local solves. It makes no bit
complexity claim for producing the tensor decomposition or bases.
-/

noncomputable section

namespace GI.Vector.Affine.Frame.Coordinate

open GI.FiniteAlgebra GI.FiniteAlgebra.Transport Chart.Action

variable {p d ℓ k : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0} p P d}

def rosterBound (m ℓ : ℕ) := Nat.log 2 m * 2^ℓ

def localBudget (m ℓ k : ℕ) := max (rosterBound m ℓ) (LocalModel.budget m ℓ k)

structure LocalTable (N : Frame.{0,0} p P d) (ℓ k : ℕ) where
  plan : Chart.Plan N (localBudget N.action.weight ℓ k)
  setup : plan.setup ≤ rosterBound N.action.weight ℓ
  rows : plan.chart.count ≤ N.action.weight ^ 4
  exact : ∀ x, Matches plan.chart.labels (plan.chart.entries x) =
    {g | N.fourthAction.act g (N.power x.source) = N.power x.target}

namespace LocalTable

variable (T : LocalTable N ℓ k)

def engine : Engine N (localBudget N.action.weight ℓ k + T.plan.chart.allowance) :=
  T.plan.engine le_rfl

theorem calls : T.engine.calls ≤ N.action.weight ^ 8 := by
  rw [show 8 = 4 * 2 from rfl,pow_mul]
  exact Nat.pow_le_pow_left T.rows 2

theorem work (x : N.VectorPair) :
    T.engine.entryWork x ≤ N.action.weight ^ 8 *
      (localBudget N.action.weight ℓ k + T.plan.chart.allowance) :=
  (T.engine.entryWork_bound x).trans (Nat.mul_le_mul_right _ T.calls)

theorem solutions (x : N.VectorPair) :
    (T.engine.input x).solutions =
      {g | N.fourthAction.act g (N.power x.source) = N.power x.target} :=
  (T.engine.solutions x).trans (T.exact x)

theorem correct [DecidableEq P] (hs : N.action.Simple) (x : N.VectorPair) (a : N.Raw)
    (ha : (T.engine.input x).Good (Fintype.card P) a) :
    x.Good (finish hs x a) := T.engine.correct x hs a ha

end LocalTable
end GI.Vector.Affine.Frame.Coordinate

namespace GI.Vector.Coordinates

open GI.FiniteAlgebra Module Equiv GI.Vector.Affine.Frame GI.Vector.Affine.Frame.Coordinate
open scoped TensorProduct

attribute [local instance] FourthPower.spaceGroup FourthPower.spaceModule

variable {p d ℓ k : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Affine.Frame.{0,0} p P d} {F : Type} [Field F] [Algebra N.powerBase.K F]

def Family.uncompressed [DecidableEq P] [DecidableEq F] [Finite F] [Algebra (ZMod p) F]
    (A : Family (N.actionOver F)) (hk : Fintype.card A.I ≤ N.action.weight^4)
    (e : Basis (Fin k) (ZMod p) F) (hl : 0 < ℓ) (hd : d.factorial ≤ 2^ℓ)
    (hg : GammaHat d N.G) (hs : N.action.Simple) (hn : 0 < N.dimension)
    (models : ∀ i, (A.actionOver (A.chart_limit hk) i).LocalModel ℓ)
    (setup : ℕ) (hz : setup ≤ rosterBound N.action.weight ℓ) : LocalTable N ℓ k := by
  let B := A.localPlan hk e hl hd hg hs hn models setup
  have h : max setup (Chart.Action.LocalModel.budget N.action.weight ℓ k) ≤
      localBudget N.action.weight ℓ k := max_le_max hz le_rfl
  refine ⟨⟨B.chart,setup,hz.trans (le_max_left _ _),?_⟩,hz,hk,?_⟩
  · intro x i
    let z := B.localSolve x i
    exact ⟨z.reply,z.exact,z.short,z.work,z.bound.trans h⟩
  exact fun x => (A.projectionOver (A.chart_limit hk)).matching x

namespace Join.Quartic

variable {X J : Type} {V : X ⊕ J → Type}
    [∀ i, AddCommGroup (V i)] [∀ i, Module F (V i)]
    {π : N.G →* Perm X}
    (S : Decompose.System (FourthPower.change F N.powerBase.representation) (extend π J) V)
    (L : ∀ j, LineBasis (projectiveFour (line S j).toProjectiveRight))
    [Fintype X] [Fintype J] [DecidableEq X] [DecidableEq J]
    [∀ i, Module.Finite F (V i)] [Nontrivial N.V]
    [DecidableEq P] [DecidableEq F] [Finite F] [Algebra (ZMod p) F]
    (e : Basis (Fin k) (ZMod p) F) (hl : 0 < ℓ) (hd : d.factorial ≤ 2^ℓ)
    (hg : GammaHat d N.G) (hs : N.action.Simple) (hn : 0 < N.dimension)
    (hm : ∀ i : X, 2 ≤ finrank F (V (.inl i)))
    (hi : ∀ i, Nat.card (ProjectiveImage.image ((moving S).slotAction i)).range ≤ 2 ^ ℓ)

def table : LocalTable N ℓ k := by
  have hw : finrank F (F ⊗[N.powerBase.K] N.V) = N.action.weight := by
    rw [finrank_baseChange,N.powerBase_dimension (N.commutant_field hs hn)]
  have hsize := (positions S hm).trans_eq hw
  have hk := (count S L).trans_eq (congrArg (fun n => n^4) hw)
  let D := (scheme S L).family
  let T := fun j => (moving S).localSlot j N.gens N.generated
    (finBasis F (End F (V (.inl j)))) (hi j)
  let xs : List X := Finset.univ.toList
  have hxs : ∀ i, i ∈ xs := fun i => Finset.mem_toList.mpr (Finset.mem_univ i)
  let models := fun i => model S L (D.chart_limit hk) i T xs hxs (Finset.nodup_toList _) hsize
  refine D.uncompressed hk e hl hd hg hs hn models (∑ j, (T j).roster.length) ?_
  have hb : ∑ j, (T j).roster.length ≤ ∑ _ : X, 2 ^ ℓ :=
    Finset.sum_le_sum fun j _ => (T j).length
  rw [Finset.sum_const,Finset.card_univ,smul_eq_mul] at hb
  exact hb.trans (Nat.mul_le_mul_right _ (Nat.le_log_of_pow_le (by decide) hsize))

end Join.Quartic
end GI.Vector.Coordinates
