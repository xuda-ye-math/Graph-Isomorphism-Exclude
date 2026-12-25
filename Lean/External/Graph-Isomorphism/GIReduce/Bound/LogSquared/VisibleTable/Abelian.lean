module

public import GIReduce.Bound.LogSquared.VisibleTable.Gather

@[expose] public section

/-!
# Stability propagates to every recursive conjugation table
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
    (next : Cells H Y.reps.length → Dialogue F c w u (Answer H))

def trial (i : Y.Index) : Dialogue F c w u (Answer H) :=
  let g := target Y v i
  (prepare D h fee hi p Y a M g).bind fun grid =>
    (next grid).bind fun z => .done (shift g z)

def abelian := gather D fee (VisibleTable.trial D h fee hi p Y a M v next)

variable (hb : B ≤ ρ.toPerm.ker) (hc : Compatible ρ (entries M))
    (hf : (μ.comp D.embed).ker ≤ ρ.toPerm.ker)
    (ht : (μ.comp D.embed).ker ≤ Y.action.toPerm.ker)
    (hv : Row.Rows (μ.comp D.embed).ker M)
    (ih : ∀ grid, Compatible Y.action (entries grid) →
      Row.Rows (μ.comp D.embed).ker grid → Checks f (next grid) →
      Exact ((next grid).run f) (Matches Y.action (entries grid)))

include hc hf ht hv ih in
theorem trial_exact (i : Y.Index) (ok : Checks f (trial D h fee hi p Y a M v next i)) :
    Exact ((trial D h fee hi p Y a M v next i).run f) (p.translated Y a (entries M) v i) := by
  let g := target Y v i
  dsimp only [trial] at ok ⊢
  rw [check_bind,check_bind] at ok
  have he := prepare_exact D h fee f hi p Y a M g hf ht hv ok.1
  have hrows : Row.Rows (μ.comp D.embed).ker ((prepare D h fee hi p Y a M g).run f) := by
    unfold Row.Rows
    rw [he]
    exact hv.branch D p Y a g hf ht
  have hnext := ih _ (he.symm ▸ p.branch_compatible Y a _ g hc.ternary) hrows ok.2.1
  rw [Exact,he] at hnext
  rw [Query.run_bind,Query.run_bind,Query.run,Exact,shift_exact,hnext]
  rfl

include hb hc hf ht hv ih in
theorem abelian_exact (ok : Checks f (VisibleTable.abelian D h fee hi p Y a M v next)) :
    Exact ((VisibleTable.abelian D h fee hi p Y a M v next).run f)
      (p.layer.table (entries M) a (p.action.act a v)) := by
  rw [← p.all_branches Y a _ v hb]
  exact gather_exact D fee f _ _ (p.branches_closed Y a _ v hb hc)
    (VisibleTable.trial_exact D h fee f hi p Y a M v next hc hf ht hv ih) ok

theorem abelian_short : Compact s ((VisibleTable.abelian D h fee hi p Y a M v next).run f) :=
  gather_short D fee f _

end GI.LogSquared.Wide.VisibleTable
end
