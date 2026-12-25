module

public import GIReduce.Bound.Ordinary.TopPrincipal.Formal.Extension
public import GIReduce.Bound.Ordinary.TopPrincipal.Formal.Node
public import GIReduce.Bound.Ordinary.Elementary.Coordinates.Fixed
public import GIReduce.Bound.Ordinary.Elementary.Coordinates.Chart

@[expose] public section

/-!
# A mixed node for a genuine tensor quotient

Construct the ambient action directly on the quotient tensor. Compare
the local transition maps with this action only on the actual subgroup.
The genuine action on the label stabilizer retains the omitted scalar.
-/

noncomputable section

namespace GI.Vector.Coordinates

open GI.FiniteAlgebra Module PiTensorProduct GI.Position.Batches.Mixed
open GI.Vector.Affine.Frame GI.Vector.Affine.Frame.Coordinate
open scoped TensorProduct

variable {p d t : ℕ} [Fact p.Prime] {P : Type} [Fintype P] {N : Affine.Frame.{0,0} p P d}
    {G X ι : Type} [Group G] [Fintype X] [DecidableEq X] [DecidableEq ι]
    {Y : Layout G X ι} {F : Type} [Field F]

namespace Slots

variable {C : Chart N} {i : Fin C.count} {I H : Type} [Group H] [Fintype I]
    {W : I → Type} [∀ x, AddCommGroup (W x)] [∀ x, Module F (W x)]
    (D : Slots F Y W) (A : C.Action i F (⨂[F] x, W x))
    (K : Subgroup (C.labels.stabilizer i)) (f : K →* Y.ambient)
    (M : TensorMotion F W H) (a : K → H)

/-- Per-slot transition checks for a fixed label. -/
structure Comparison where
  lines : I → Prop
  [dec : DecidablePred lines]
  lineChart : ∀ x, lines x → W x ≃ₗ[F] F
  pinned : ∀ x, lines x → ¬D.small x
  slots : ∀ k, D.Matches lines (f k) (M.π (a k)) (M.lift (a k))

attribute [instance] Comparison.dec

variable (checks : D.Comparison K f M a)
    (hA : ∀ k : K, ∃ c : Fˣ, ∀ v, A.ρ.act k.val v = (c : F) • M.operator (a k) v)

include checks hA in
theorem actual_factor (k : K) :
    ∃ c : Fˣ, ∀ v, D.extension.operator (f k) v = (c : F) • A.ρ.act k.val v := by
  obtain ⟨b,hb⟩ := hA k
  obtain ⟨c,hc⟩ := D.factor checks.lines checks.lineChart checks.pinned _ _ _ (checks.slots k)
  refine ⟨(b*c)⁻¹,fun v => ?_⟩
  change ∀ z, M.operator (a k) z = _ at hc
  rw [hb,hc,← mul_smul,← Units.val_mul,← mul_smul,← Units.val_mul,mul_assoc,inv_mul_cancel,
    Units.val_one,one_smul]

def toFormal (r : Chart.Action.RosterData Y t) (gens : List K) (hgens : listGroup gens = ⊤)
    {n : ℕ} (basis : Basis (Fin n) F (⨂[F] x, W x)) : A.Formal K Y t where
  toRosterData := r
  map := f
  gens := gens
  generated := hgens
  model := D.extension.projective
  one := D.extension.operator_one
  disjoint _ _ hd _ hg hlg _ hh hlh := D.disjoint hd hg hlg hh hlh
  factor := D.actual_factor A K f M a checks hA
  n := n
  basis := basis

end Slots

namespace Decomposition.Scheme

attribute [local instance] FourthPower.spaceGroup FourthPower.spaceModule

variable [Algebra N.powerBase.K F] {D : Decomposition (N.actionOver F)}
    (S : D.Scheme) (hk : Fintype.card S.family.I ≤ N.dimension^132)
    (i : Fin (Fintype.card S.family.I))

abbrev numberedSlot := S.Slot (S.family.numbering i)

variable (T : Slots F Y (S.numberedSlot i))
    (K : Subgroup ((S.family.chartOver hk).labels.stabilizer i))
    (f : K →* Y.ambient)

abbrev checksOver := T.Comparison K f (S.fixed (S.family.numbering i))
  (fun k => S.family.stabilizer S.family.numbering i k.val)

def formalOver (checks : S.checksOver hk i T K f)
    (r : Chart.Action.RosterData Y t) (gens : List K) (hgens : listGroup gens = ⊤)
    {n : ℕ} (basis : Basis (Fin n) F (S.family.W (S.family.numbering i))) :
    (S.family.actionOver hk i).Formal K Y t :=
  T.toFormal (S.family.actionOver hk i) K f (S.fixed (S.family.numbering i))
    (fun k => S.family.stabilizer S.family.numbering i k.val) checks (fun k => by
      obtain ⟨c,hc⟩ := S.fixed_act _ (S.family.stabilizer S.family.numbering i k.val)
      refine ⟨c,fun v => ?_⟩
      rw [S.family.action_eq]
      exact hc v) r gens hgens basis

end Decomposition.Scheme
end GI.Vector.Coordinates
