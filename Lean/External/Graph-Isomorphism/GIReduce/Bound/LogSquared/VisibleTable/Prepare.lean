module

public import GIReduce.Bound.LogSquared.VisibleTable.Impose

@[expose] public section

/-!
# Visibility of the three conjugation constraints
-/
noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.VisibleTable
open GI.Bound GI.Faithful GI.Faithful.Ordinary GI.Tables GI.Tables.Fixed
open GI.Vector.Homogeneous.Terminal GI.LogSquared.Wide.TerminalEntry
variable {d w u N k s n m : ℕ} {j : Internal d} {c : Rules} {F : Frame j}
    {G L H : Type} [Group G] [Group L] [Group H] {R : Numbered k s G}
    {μ : G →* L} {T : Hint d R μ} (D : Scope R H)
    (h : Gateway T F c w u N) (fee : ℕ) (f : Inputs F c w u)
open Series
variable (hi : μ.ker ≤ D.embed.range)
open GI.Tables.Fixed.OrbitLayer
variable {B U : Subgroup H} [B.Normal] [U.Normal] [DecidablePred (· ∈ B)]
    {ρ : RightAction H (Fin n)} (p : OrbitLayer ρ U) (Y : Transversal B U)
    (a : Fin p.count) (M : Cells H n) (v : H)

def prepare : Dialogue F c w u (Cells H Y.reps.length) :=
  .charge fee (matrix fun i j => impose D h fee hi (p.constraints D Y a M v i j))

theorem prepare_exact (hf : (μ.comp D.embed).ker ≤ ρ.toPerm.ker)
    (ht : (μ.comp D.embed).ker ≤ Y.action.toPerm.ker)
    (hv : Row.Rows (μ.comp D.embed).ker M) (ok : Checks f (prepare D h fee hi p Y a M v)) :
    entries ((prepare D h fee hi p Y a M v).run f) = p.branch Y a (entries M) v := by
  rw [prepare,Query.run]
  apply matrix_exact f _ _ _ ok
  intro i j okij
  rw [← p.constraints_exact D]
  exact (impose_trace D h fee f hi _).2.2.2 (hv.constraints D p Y a v hf ht i j) okij

theorem prepare_short : SmallCells s ((prepare D h fee hi p Y a M v).run f) := by
  rw [prepare,Query.run]
  exact matrix_short f _ (fun i j => (impose_trace D h fee f hi _).2.2.1)

theorem prepare_bound (bM : Meter) :
    bM.cost f (prepare D h fee hi p Y a M v) ≤ bM.read fee 0 + Y.reps.length^2*bM.read (4*fee) 3 := by
  rw [prepare,Meter.charge]
  apply Nat.add_le_add_left
  apply matrix_bound
  intro i j
  have ht := impose_trace D h fee f hi (p.constraints D Y a M v i j)
  exact bM.bound f ht.1.le ht.2.1

end GI.LogSquared.Wide.VisibleTable
end
