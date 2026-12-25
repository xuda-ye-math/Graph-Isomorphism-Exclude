module

public import GIReduce.Bound.Ordinary.TopPrincipal.Quartic.Table
public import GIReduce.Vector.Homogeneous.Quartic.Terminal.Relative
public import GITheory.Group.Simple.NormalImages

@[expose] public section

/-!
# Local tests over a permutation cover

The position solver uses only the outer permutation image. Its degree
bound follows from the kernel of the linear action. Pullback, scalar
recovery and final compression use the original permutation domain.
-/

noncomputable section

namespace GI.Vector.Affine.Frame.Coordinate.Chart

open GI.FiniteAlgebra GI.FiniteAlgebra.Transport GI.Position.Batches.Mixed GI.Primitive
open GI.Faithful GI.Tables Module

variable {p d b ℓ k : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0} p P d} {C : Chart N} {i : Fin C.count}

def relativeDispatch [DecidableEq P] (C : Chart N) (x : N.VectorPair) (i : Fin C.count)
    (r : Dispatch.Result (C.fixed x i) 0 b) : C.Local x i b where
  reply := shrink (Fixed.Scope.stabilizer (Homogeneous.Relative.presentation N) C.labels i).base
    r.answer
  exact := (shrink_exact _ _).trans r.correct
  short := shrink_compact _ _
  work := r.work
  bound := by simpa only [add_zero,zero_add,mul_one] using r.bound

namespace Action.Formal

variable {F V : Type} [Field F] [AddCommGroup V] [Module F V]
    {X G ι : Type} [Group G] [Fintype X] [DecidableEq X] [DecidableEq ι]
    {A : C.Action i F V} {Y : Layout G X ι} (D : A.Formal ⊤ Y ℓ)

def Respects : Prop :=
  ∀ u : (⊤ : Subgroup (C.labels.stabilizer i)), u.val.val ∈ N.action.left.ker →
    Y.outer D.map u = 1

theorem relativeBound (h : D.Respects) : GammaHat d (Y.outer D.map.range.subtype).range := by
  let q := N.action.left.rangeRestrict.comp
    ((C.labels.stabilizer i).subtype.comp (⊤ : Subgroup (C.labels.stabilizer i)).subtype)
  let f := (Y.outer D.map.range.subtype).rangeRestrict.comp D.φ
  have hf : Function.Surjective f :=
    (Y.outer D.map.range.subtype).rangeRestrict_surjective.comp D.onto
  have hk : q.ker ≤ f.ker := by
    intro u hu
    exact Subtype.ext (h u (congrArg Subtype.val (MonoidHom.mem_ker.mp hu)))
  obtain ⟨z,hz,_⟩ := Simple.descend_range q f hf hk
  exact GammaHat.of_surjective z hz (N.bounded.subgroup q.range)

variable [DecidableEq P] [DecidableEq G] [Finite G] [DecidableEq F] [Finite F]
    [Algebra (ZMod p) F] (e : Basis (Fin k) (ZMod p) F)
    (hl : 0 < ℓ) (hd : d.factorial ≤ 2^ℓ) (h : D.Respects)

def relativeLines (v w : V) :
    Dispatch.Result (A.lines v w) 0 (localRequestBound (Fintype.card X) ℓ) := by
  let D' := D.widen (Nat.le_add_right ℓ (height (Fintype.card X)))
  letI := D'.pointType
  let M := D'.node v w 1
  have hs : Pick.SimpleBound ℓ (M.A.outer M.η).range :=
    Pick.SimpleBound.gamma (D.relativeBound h).gamma hd
  let r := M.localSolve e hl le_rfl hs
  let K : Subgroup (C.labels.stabilizer i) := ⊤
  let u := N.numbered.toPerm.comp ((C.labels.stabilizer i).subtype.comp K.subtype)
  have hu : Function.Injective u := N.numberedDomain.faithful.comp
    ((C.labels.stabilizer i).subtype_injective.comp K.subtype_injective)
  let z := (M.pull u hu D'.φ D'.gens D'.generated D'.onto r).replace
    ((Set.ext (D'.same v w 1)).trans (A.test_eq v w K 1))
  exact (Dispatch.Result.embed 1 z).replace
    (Set.inter_eq_self_of_subset_left fun _ _ => Subgroup.mem_top _)

def relativeEntry (x : N.VectorPair) :
    C.Local x i (localRequestBound (Fintype.card X) ℓ + D.n + (k+1)^30) :=
  C.relativeDispatch x i (A.recover D.basis e x
    (D.relativeLines e hl hd h (A.π x.source) (A.π x.target)))

end Action.Formal

namespace Action.LocalModel

variable {F V : Type} [Field F] [AddCommGroup V] [Module F V]
    {A : C.Action i F V} (D : A.LocalModel ℓ)
    [DecidableEq P] [DecidableEq F] [Finite F]
    [Algebra (ZMod p) F] (e : Basis (Fin k) (ZMod p) F)
    (hl : 0 < ℓ) (hd : d.factorial ≤ 2^ℓ) (h : D.formal.Respects)

def relativeEntry (hn : finrank F V ≤ N.action.weight^4) (x : N.VectorPair) :
    C.Local x i (budget N.action.weight ℓ k) := by
  let z := D.formal.relativeEntry e hl hd h x
  refine ⟨z.reply,z.exact,z.short,z.work,z.bound.trans ?_⟩
  rw [finrank_eq_card_basis D.formal.basis,Fintype.card_fin] at hn
  apply Nat.add_le_add_right
  apply Nat.add_le_add _ hn
  exact Nat.pow_le_pow_right (by decide)
    (Nat.mul_le_mul_left _ (Nat.add_le_add_right
      (Nat.le_log_of_pow_le (by decide) D.positions) _))

end Action.LocalModel
end GI.Vector.Affine.Frame.Coordinate.Chart
