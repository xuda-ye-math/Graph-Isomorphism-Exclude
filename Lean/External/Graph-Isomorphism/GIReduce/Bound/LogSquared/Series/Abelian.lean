module

public import GIReduce.Bound.LogSquared.Series.Prepare

@[expose] public section

/-!
# All target lifts at an abelian step
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Series
open GI.Bound GI.Faithful GI.Faithful.Ordinary GI.Tables
open GI.Faithful.Ordinary.Table.Local
variable {d w u N t s : ℕ} {j : Internal d} {c : Rules} {F : Frame j}
    {G : Type} [Group G] {R : Numbered d s G} (S : Split R)
open GI.Tables.Fixed GI.Vector.Homogeneous.Terminal
variable {H : Type} [Group H] {n k : ℕ} {τ : RightAction H (Fin k)}
    (D : Scope R H) (ρ : RightAction H (Fin n))

variable {S} (h : Labels.Margin S F c w u N) (fee : ℕ) (f : Inputs F c w u)

open GI.Tables.Fixed.OrbitLayer
variable {B U : Subgroup H} [B.Normal] [U.Normal] [DecidablePred (· ∈ B)]
    {ρ : RightAction H (Fin n)} (p : OrbitLayer ρ U) (L : Transversal B U)
    (a : Fin p.count) (M : Cells H n) (v : H)
    (next : Cells H L.reps.length → Dialogue F c w u (Answer H))

def trial (i : L.Index) : Dialogue F c w u (Answer H) :=
  let g := target L v i
  (prepare D h fee p L a M g).bind fun grid =>
    (next grid).bind fun z => .done (shift g z)

def abelian := gather D fee (trial D h fee p L a M v next)

variable (hb : B ≤ ρ.toPerm.ker) (hc : Compatible ρ (entries M))
    (ih : ∀ grid, Compatible L.action (entries grid) → Checks f (next grid) →
      Exact ((next grid).run f) (Matches L.action (entries grid)))

include hc ih in
theorem trial_exact (i : L.Index) (ok : Checks f (trial D h fee p L a M v next i)) :
    Exact ((trial D h fee p L a M v next i).run f) (p.translated L a (entries M) v i) := by
  let g := target L v i
  dsimp only [trial] at ok ⊢
  rw [check_bind,check_bind] at ok
  have he := prepare_exact D h fee f p L a M g ok.1
  have hv := ih _ (he.symm ▸ p.branch_compatible L a _ g hc.ternary) ok.2.1
  rw [Exact,he] at hv
  rw [Query.run_bind,Query.run_bind,Query.run,Exact,shift_exact,hv]
  rfl

include hb hc ih in
theorem abelian_exact (ok : Checks f (abelian D h fee p L a M v next)) :
    Exact ((abelian D h fee p L a M v next).run f)
      (p.layer.table (entries M) a (p.action.act a v)) := by
  rw [← p.all_branches L a _ v hb]
  exact gather_exact D fee f _ _ (p.branches_closed L a _ v hb hc)
    (trial_exact D h fee f p L a M v next hc ih) ok

theorem abelian_short : Compact s ((abelian D h fee p L a M v next).run f) :=
  gather_short D fee f _


end GI.LogSquared.Wide.Series
end
