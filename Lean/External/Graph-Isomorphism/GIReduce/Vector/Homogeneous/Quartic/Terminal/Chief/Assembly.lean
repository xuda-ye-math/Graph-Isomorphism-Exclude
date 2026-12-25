module

public import GIReduce.Vector.Homogeneous.Quartic.Terminal.Chief.Labels
public import GIReduce.Vector.Homogeneous.Quartic.Terminal.Chief.Plan

@[expose] public section

/-!
# The fourth-power table on the original cover

The moving slot count and each projective image have separate bounds.
The resulting table retains both the local work ledger and the proof
that all labels factor through the original linear image.
-/

noncomputable section

namespace GI.Vector.Coordinates.Join.Quartic

open GI.FiniteAlgebra Module Equiv GI.Vector.Affine.Frame GI.Vector.Affine.Frame.Coordinate
open scoped TensorProduct

attribute [local instance] FourthPower.spaceGroup FourthPower.spaceModule

variable {p d ℓ k : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Affine.Frame.{0,0} p P d} {F : Type} [Field F] [Algebra N.powerBase.K F]
    {X J : Type} {V : X ⊕ J → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module F (V i)]
    {π : N.G →* Perm X}
    (S : Decompose.System (FourthPower.change F N.powerBase.representation) (extend π J) V)
    (L : ∀ j, LineBasis (projectiveFour (line S j).toProjectiveRight))
    [Fintype X] [Fintype J] [DecidableEq X] [DecidableEq J]
    [∀ i, Module.Finite F (V i)] [Nontrivial N.V]
    [DecidableEq P] [DecidableEq F] [Finite F] [Algebra (ZMod p) F]
    (e : Basis (Fin k) (ZMod p) F) (hl : 0 < ℓ) (hd : d.factorial ≤ 2^ℓ)
    (hπ : N.action.left.ker ≤ π.ker) (hs : N.action.Simple) (hn : 0 < N.dimension)
    (hm : ∀ i : X, 2 ≤ finrank F (V (.inl i)))
    (hi : ∀ i, Nat.card (ProjectiveImage.image ((moving S).slotAction i)).range ≤ 2 ^ ℓ)

def relative : {T : LocalTable N ℓ k // N.action.left.ker ≤ T.plan.chart.labels.toPerm.ker} := by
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
  have respects : ∀ i, (models i).Respects := fun i =>
    relative_model S L (D.chart_limit hk) i T xs hxs (Finset.nodup_toList _) hsize hπ
  have hb : ∑ j, (T j).roster.length ≤ ∑ _ : X, 2 ^ ℓ :=
    Finset.sum_le_sum fun j _ => (T j).length
  rw [Finset.sum_const,Finset.card_univ,smul_eq_mul] at hb
  have hz := hb.trans (Nat.mul_le_mul_right _ (Nat.le_log_of_pow_le (by decide) hsize))
  exact ⟨D.relativeUncompressed hk e hl hd hs hn models respects _ hz,
    relative_fixed S L (D.chart_limit hk)⟩

end GI.Vector.Coordinates.Join.Quartic
