module

public import GIReduce.Position.Batches.Mixed.AnnotationRules
public import GIReduce.Position.Batches.Mixed.Dispatch
public import GIReduce.Position.Batches.Issued

@[expose] public section

/-!
# Recording the computed basis on recursive edges

The job's target row determines the list of eligible lifts to retain.
Its basis is computed before forgetting the job identifier. The
annotation also records the local commutation condition. Neither is
requested from the recursive service.
-/

noncomputable section

namespace GI.Position.Batches.Mixed.Node

open GI.FiniteAlgebra Module BudgetTest

universe u v w
variable {G P : Type} {ι : Type v} {F : Type w} {t : ℕ}
  [Group G] [DecidableEq ι] [Field F] [Fintype P] [DecidableEq P]
  [DecidableEq G] [DecidableEq F]
  (N : Node.{u} G ι P F t) (C : N.Cover)
  {c k : ℕ} [Fact c.Prime] [Algebra (ZMod c) F] (e : Basis (Fin k) (ZMod c) F)

def canonical (p : N.Rows) (i : p.Index) (q : N.Vector p i) : N.Coefficients p i q :=
  standardBasis (rowEndBasis (N.spaceBasis p i)) q.B.toSubmodule

structure Registered (i : C.p.Index) (q : N.Vector C.p i) where
  valid : N.Valid C.p i q
  basis : N.Coefficients C.p i q
  standard : basis = N.canonical C.p i q

def Marker : Question C.p N.D N.x → Type (max u w)
  | .inl ⟨i,.inl q⟩ => N.Registered C i q
  | _ => PUnit

variable [Finite G]

def entry_data (i j : C.p.Index) :
    Annotated (fun q => N.Marker C (.inl ⟨i,q⟩))
      (N.R.entry C.p N.D N.hc C.covers e N.a N.b N.x N.y i j) := by
  unfold Presentation.entry Layout.cellProgram
  apply Annotated.assemble
  intro q
  unfold Family.ordinaryScan
  split
  · exact PUnit.unit
  unfold Family.ordinary
  apply Annotated.chain
  · unfold Context.Corrections.gatherOver
    apply Annotated.gather
    intro u
    let B := C.p.atRow i
    let E := N.R.corrections N.D e N.a N.b N.x B
    let rs := N.R.cyclic B N.D N.b N.x
    have hr := (N.R.cyclic_spec B N.D N.b N.x).2.2
    let gs := N.D.listEligible e N.a N.b rs (N.R.elements B) hr
    have hg : ∀ g, g ∈ gs :=
      N.D.listEligible_complete e N.a N.b rs _ hr (N.R.elements_complete B)
    let w := trim N.A.action B
    exact ⟨smaller_local C.p N.D N.hc N.x i _ rfl,
      E.rowBasis N.a N.b rs hr (N.spaceBasis C.p i) gs hg w u.1,
      E.rowBasis_standard N.a N.b rs hr (N.spaceBasis C.p i) gs hg w u.1⟩
  · exact fun _ => PUnit.unit

def data :
    Annotated (N.Marker C) (N.R.relax C.p N.D N.hc C.covers e N.a N.b N.x N.y) := by
  unfold Presentation.relax
  apply Annotated.link
  · unfold Presentation.table
    apply Annotated.grid
    exact N.entry_data C e
  · exact fun _ => PUnit.unit

abbrev Detailed := Σ q, N.Marker C q

def program := Annotated.program _ (N.data C e)

end GI.Position.Batches.Mixed.Node
