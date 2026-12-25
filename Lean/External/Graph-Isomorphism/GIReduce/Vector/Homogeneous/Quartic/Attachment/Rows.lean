module

public import GIReduce.Vector.Homogeneous.Quartic.Attachment.Base
public import GITheory.Abelian.Types.RowsMoves
public import GITheory.Abelian.Types.RowsPull

@[expose] public section

/-!
# Independent rows and their simultaneous subgroup

Transport each column back to a single base block. In these coordinates
the action at every row is the same stabilizer action. A simultaneous
element uses the right-action cocycle tᵢ g tᵢᵍ⁻¹. Its top is retained even
when the action on the base block forgets elements of the cover.
-/

noncomputable section

namespace GI.Vector.Homogeneous.Relative

open GI.FiniteAlgebra GI.Abelian GI.FiniteAlgebra.Transport GI.Vector.Homogeneous.Split

variable {p d u w t : ℕ} [Fact p.Prime] {P I : Type} [Fintype P]
    {N : GI.Vector.Affine.Frame.{0,0} p P d}
    (A : Relative N u w t) (S : System A.linear A.top.ker I) [Fintype I]

variable [DecidableEq I] (o : I)

theorem align_output (i : I) : A.output (A.align S o i) = 1 := by
  have h := (A.align_spec S o i).2
  rwa [A.kernel,MonoidHom.mem_ker] at h

def transport (i : I) (g : N.G) : A.fix S o :=
  ⟨A.align S o i * g * (A.align S o ((A.onBlocks S).act i g))⁻¹,by
    change (A.onBlocks S).act o _ = o
    rw [RightAction.act_mul,RightAction.act_mul,(A.align_spec S o i).1]
    exact ((A.onBlocks S).act_eq_iff _ _ _).mp (A.align_spec S o _).1⟩

theorem transport_top (i : I) (g : N.G) :
    A.blockTop S o (A.transport S o i g) = A.output g := by
  change A.output (_ * g * _⁻¹) = _
  rw [map_mul,map_mul,map_inv,A.align_output,A.align_output,inv_one,one_mul,mul_one]

theorem transport_one (i : I) : A.transport S o i 1 = 1 := by
  apply Subtype.ext
  change A.align S o i * 1 * (A.align S o ((A.onBlocks S).act i 1))⁻¹ = 1
  rw [RightAction.act_one,mul_one,mul_inv_cancel]

theorem transport_mul (i : I) (g h : N.G) :
    A.transport S o i (g*h) =
      A.transport S o i g * A.transport S o ((A.onBlocks S).act i g) h := by
  apply Subtype.ext
  simp only [transport,Subgroup.coe_mul,RightAction.act_mul]
  group

variable [AttachmentOrder I]

def inducedRow (i : I) (g : N.G) : A.syncBase S o :=
  ⟨(A.transport S o i g,A.visibleTop S g),
    (A.transport_top S o i g).trans (A.oldPart_apply S g).symm⟩

theorem inducedRow_top (i : I) (g : N.G) :
    A.baseTop S o (A.inducedRow S o i g) = A.visibleTop S g := rfl

theorem inducedRow_one (i : I) : A.inducedRow S o i 1 = 1 :=
  A.base_ext S o (A.transport_one S o i) (map_one (A.visibleTop S))

theorem inducedRow_mul (i : I) (g h : N.G) :
    A.inducedRow S o i (g*h) =
      A.inducedRow S o i g * A.inducedRow S o ((A.onBlocks S).act i g) h :=
  A.base_ext S o (A.transport_mul S o i g h) (map_mul (A.visibleTop S) g h)

abbrev baseColumn (i : I) (x : N.V) :=
  S.wanted o (A.denote (A.align S o i)) x

omit [AttachmentOrder I] in
theorem baseColumn_val (i : I) (x : N.V) :
    (A.baseColumn S o i x).val = A.linear.act (A.denote (A.align S o i))⁻¹ (S.cut i x) :=
  S.wanted_val x (A.align_spec S o i).1

abbrev rowLinear := (S.localLinear A.topProjection o).vectors.comap (A.baseAction S o)

theorem transport_linear (i : I) (g : N.G) (x : N.V) :
    ((A.rowLinear S o).act (A.baseColumn S o i x) (A.inducedRow S o i g)).val =
      A.linear.act (A.denote (A.align S o ((A.onBlocks S).act i g)))⁻¹
        (A.linear.act (A.denote g) (S.cut i x)) := by
  have h := A.joint_action S o (A.transport S o i g) (A.baseColumn S o i x)
  refine (congrArg Subtype.val h).trans ?_
  change N.action.act (A.transport S o i g).val (A.baseColumn S o i x).val = _
  rw [← A.acts,A.baseColumn_val]
  simp only [transport,map_mul,map_inv,LinearRight.act_mul]
  rw [show A.linear.act (A.denote (A.align S o i))
    (A.linear.act (A.denote (A.align S o i))⁻¹ (S.cut i x)) = _ from
      A.linear.vectors.inv_act _ _]

variable (y : N.VectorPair)

def baseTable : Table (A.syncBase S o) I := fun i j =>
  {z | (A.newBlocks S).act i (A.baseTop S o z) = j ∧
    (A.rowLinear S o).act (A.baseColumn S o i y.source) z = A.baseColumn S o j y.target}

def baseRows : (A.baseProjection S o).Rows I where
  action := A.newBlocks S
  table := A.baseTable S o y
  compatible := {
    moves := fun _ _ _ h => h.1
    ternary := fun _ _ _ _ _ _ _ hg hh hk => ⟨by
      rw [map_mul,map_mul,map_inv]
      exact (A.newBlocks S).act_ternary hg.1 hh.1 hk.1,
      (A.rowLinear S o).act_ternary hg.2 hh.2 hk.2⟩ }

def baseFactors : (A.baseRows S o y).Factors (A.fullFactors S o) where
  project _ := A.baseProject S o
  onto _ := A.baseProject_onto S o
  silent i k z hk := by
    change (_ ∧ (S.localLinear A.topProjection o).act (A.baseAction S o (k.val*z)) _ = _) ↔
      _ ∧ (S.localLinear A.topProjection o).act (A.baseAction S o z) _ = _
    simp only [map_mul,MonoidHom.mem_ker.mp k.property,(A.baseProject_ker S o k).mp hk,one_mul]
  move _ g h := A.baseProject_move S o g h

def diagonal : N.G →* (A.baseRows S o y).group where
  toFun g := (A.baseRows S o y).pack (A.visibleTop S g) (fun i => A.inducedRow S o i g)
    (fun _ => rfl)
  map_one' := (A.baseRows S o y).group_ext (map_one (A.visibleTop S)) (fun i => A.inducedRow_one S o i)
  map_mul' g h := (A.baseRows S o y).group_ext (map_mul (A.visibleTop S) g h) fun i => by
    rw [Types.Projection.Rows.atRow_mul]
    change A.inducedRow S o i (g*h) = A.inducedRow S o i g *
      A.inducedRow S o ((A.newBlocks S).act i (A.visibleTop S g)) h
    rw [A.newBlocks_apply,A.inducedRow_mul]

theorem diagonal_top (g : N.G) :
    (A.baseRows S o y).outer (A.diagonal S o y g) = A.visibleTop S g := rfl

theorem diagonal_at (g : N.G) (i : I) :
    (A.baseRows S o y).atRow (A.diagonal S o y g) i = A.inducedRow S o i g := rfl

theorem diagonal_entry (i j : I) (g : N.G) :
    A.inducedRow S o i g ∈ A.baseTable S o y i j ↔
      A.denote g ∈ S.table y.source y.target i j := by
  change (A.newBlocks S).act i (A.baseTop S o (A.inducedRow S o i g)) = j ∧
    (A.rowLinear S o).act _ _ = _ ↔ (A.onBlocks S).act i g = j ∧ _
  rw [A.inducedRow_top,A.newBlocks_apply]
  refine and_congr_right fun h => ?_
  rw [← Subtype.val_inj,A.transport_linear,h,A.baseColumn_val]
  exact (A.linear.vectors.actEquiv _).injective.eq_iff

theorem diagonal_exact :
    (A.diagonal S o y) ⁻¹' (A.baseRows S o y).solutions = y.solutions := by
  change _ = {g | N.action.act g y.source = y.target}
  rw [← A.solution,← S.table_matches]
  ext g
  refine forall_congr' fun i => ?_
  change A.inducedRow S o i g ∈ A.baseTable S o y i ((A.newBlocks S).act i (A.visibleTop S g)) ↔ _
  rw [A.newBlocks_apply,A.diagonal_entry]
  rfl


end GI.Vector.Homogeneous.Relative

