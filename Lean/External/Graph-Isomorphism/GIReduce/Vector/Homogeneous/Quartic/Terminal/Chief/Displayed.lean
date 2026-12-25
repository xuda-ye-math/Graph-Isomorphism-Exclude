module

public import GITheory.FPT.Classification
public import GIReduce.Vector.Homogeneous.Quartic.Terminal.Chief.EvaluationPlan
public import GIReduce.Bound.Ordinary.TopPrincipal.Quartic.Width
public import GIReduce.Bound.Ordinary.TopPrincipal.Isotropic.NativeSlot
public import GIReduce.Vector.Homogeneous.Quartic.Terminal.Chief.Table

@[expose] public section

/-!
# A single local table over the native field

A chosen basis of the coefficient field and a chosen line family
determine the coordinates. The caller specifies the active position
order, the bases for comparing projective actions, and coordinates
on each label space before specifying the final row order. The local
line test uses the prime-field evaluation algorithm. Kernel inclusion
continues to hold on the original cover.
-/

noncomputable section

namespace GI.Vector.Affine.Frame.Coordinate.Chart.Action.LocalModel

open Module

variable {p d ℓ : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0} p P d} {C : Chart N} {i : Fin C.count}
    {F V : Type} [Field F] [AddCommGroup V] [Module F V] {A : C.Action i F V}
    (D : A.LocalModel ℓ) {n : ℕ} (b : Basis (Fin n) F V)

/-- Replace the coordinates used by the local solver. Neither the
projective motion nor the label stabilizer depends on those coordinates. -/
def inBasis : A.LocalModel ℓ :=
  { D with formal := { D.formal with n := n, basis := b } }

theorem inBasis_basis : (D.inBasis b).formal.basis = b := rfl

theorem inBasis_respects : (D.inBasis b).Respects ↔ D.Respects := Iff.rfl

end GI.Vector.Affine.Frame.Coordinate.Chart.Action.LocalModel

namespace GI.Vector.Coordinates

open GI.FiniteAlgebra Module

/-- Give coordinates on each actual label space before numbering the labels. -/
abbrev Family.LabelBases {F G V : Type} [Field F] [Group G]
    [AddCommGroup V] [Module F V] {ρ : LinearRight F G V} (A : Family ρ) :=
  ∀ j : A.I, Σ n : ℕ, Basis (Fin n) F (A.W j)

end GI.Vector.Coordinates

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

/-- Use the given enumeration of moving positions and the given
endomorphism bases when generating the local projective actions. -/
def displayedRelative (s : List X) (all : ∀ i, i ∈ s) (uniq : s.Nodup)
    {rank : X → ℕ} (linear : ∀ i, Basis (Fin (rank i)) F (End F (V (.inl i))))
    (labels : (scheme S L).family.LabelBases) :
    {T : LocalTable N ℓ k // N.action.left.ker ≤ T.plan.chart.labels.toPerm.ker} := by
  have hw : finrank F (F ⊗[N.powerBase.K] N.V) = N.action.weight := by
    rw [finrank_baseChange,N.powerBase_dimension (N.commutant_field hs hn)]
  have hsize := (positions S hm).trans_eq hw
  have hk := (count S L).trans_eq (congrArg (fun n => n^4) hw)
  let D := (scheme S L).family
  let T := fun j => (moving S).localSlot j N.gens N.generated
    (linear j) (hi j)
  let models := fun i => (model S L (D.chart_limit hk) i T s all uniq hsize).inBasis
    (labels (D.numbering i)).2
  have respects : ∀ i, (models i).Respects := fun i =>
    relative_model S L (D.chart_limit hk) i T s all uniq hsize hπ
  have hb : ∑ j, (T j).roster.length ≤ ∑ _ : X, 2 ^ ℓ :=
    Finset.sum_le_sum fun j _ => (T j).length
  rw [Finset.sum_const,Finset.card_univ,smul_eq_mul] at hb
  have hz := hb.trans (Nat.mul_le_mul_right _ (Nat.le_log_of_pow_le (by decide) hsize))
  exact ⟨D.evaluationUncompressed hk e hl hd hs hn models respects _ hz,
    relative_fixed S L (D.chart_limit hk)⟩

end GI.Vector.Coordinates.Join.Quartic

namespace GI.Vector.Affine.Frame.Chief

open Module GI.FiniteAlgebra GI.Vector.Coordinates GI.Bound.CurrentTop

attribute [local instance] FourthPower.spaceGroup FourthPower.spaceModule

variable {p d k : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0} p P d} [Nontrivial N.V] (C : N.Chief)

/-- The coefficient width need not equal the full dimension. -/
theorem native_width (e : Basis (Fin k) (ZMod p) N.powerBase.K) :
    k ≤ N.dimension := by
  have hw : finrank (ZMod p) N.powerBase.K = k := by
    rw [finrank_eq_card_basis e, Fintype.card_fin]
  rw [← N.powerBase.dim_mul, hw]
  exact Nat.le_mul_of_pos_right _ finrank_pos

abbrev NativeLines (j : C.otherSlots) :=
  LineBasis (projectiveFour
    (Join.line (π := C.activePerm) (C.refined N.powerBase.K) j).toProjectiveRight)

theorem lines_possible (j : C.otherSlots) : Nonempty (C.NativeLines j) :=
  C.native_lines_over j.val (C.other_abelian j) N.powerBase.K _
    (fun g => C.refinement.other N.powerBase.K g j)

/-- These are the choices used by the local table. The caller chooses
the lines, the coordinates and the order of the active positions. -/
structure Displayed where
  fields : Basis (Fin k) (ZMod p) N.powerBase.K
  lines : ∀ j, C.NativeLines j
  labels : (Join.Quartic.scheme (π := C.activePerm) (C.refined N.powerBase.K) lines).family.LabelBases
  order : List C.activeSlots
  full : ∀ i, i ∈ order
  unique : order.Nodup
  rank : C.activeSlots → ℕ
  linear : ∀ i, Basis (Fin (rank i)) N.powerBase.K
    (End N.powerBase.K (Fin (C.refinement.dim (.inl i)) → N.powerBase.K))

variable [DecidableEq P] (hd : 5 ≤ d) (main : GI.CFSG.Factors)

def displayedTable (D : C.Displayed (k := k)) :
    {T : Coordinate.LocalTable N (20282 * eta d) N.dimension //
      N.action.left.ker ≤ T.plan.chart.labels.toPerm.ker} := by
  letI : DecidableEq N.powerBase.K := fun x y =>
    decidable_of_iff (D.fields.equivFun x = D.fields.equivFun y)
      D.fields.equivFun.injective.eq_iff
  have hℓ : 0 < 20282 * eta d :=
    Nat.mul_pos (by decide) ((by decide : 0 < 7).trans_le (Abelian.Realize.eta_seven hd))
  have hf : d.factorial ≤ 2 ^ (20282 * eta d) :=
    (Nat.le_pow_clog (by decide : 1 < 2) _).trans (Nat.pow_le_pow_right (by decide)
      ((le_max_right _ _ : Nat.clog 2 d.factorial ≤ eta d).trans
        (Nat.le_mul_of_pos_left _ (by decide))))
  have hm : ∀ i : C.activeSlots, 2 ≤ finrank N.powerBase.K
      (Fin (C.refinement.dim (.inl i)) → N.powerBase.K) := by
    intro i
    rw [finrank_pi, Fintype.card_fin]
    exact (C.refinement_degree i).1
  let T := Join.Quartic.displayedRelative (π := C.activePerm)
    (C.refined N.powerBase.K) D.lines D.fields hℓ hf C.invisible_perm
    C.simple C.positive hm (C.relative_order N.powerBase.K main)
    D.order D.full D.unique D.linear D.labels
  exact ⟨T.val.widenField (native_width D.fields), T.property⟩

/-- Both consumers can use the order of an actual list. Kernel
inclusion survives the renumbering, including an empty list. -/
def orderedTable (D : C.Displayed (k := k)) {m : ℕ}
    (e : Fin m ≃ Fin (C.displayedTable hd main D).val.plan.chart.count) :
    {T : Coordinate.LocalTable N (20282 * eta d) N.dimension //
      N.action.left.ker ≤ T.plan.chart.labels.toPerm.ker} :=
  let Z := C.displayedTable hd main D
  ⟨Z.val.reordered e, Z.val.reordered_kernel e Z.property⟩

theorem orderedTable_matrix (D : C.Displayed (k := k)) {m : ℕ}
    (e : Fin m ≃ Fin (C.displayedTable hd main D).val.plan.chart.count)
    (x : N.VectorPair) (i j : Fin m) :
    (C.orderedTable hd main D e).val.engine.matrix x i j =
      (C.displayedTable hd main D).val.engine.matrix x (e i) (e j) :=
  (C.displayedTable hd main D).val.reordered_matrix e x i j

end GI.Vector.Affine.Frame.Chief
