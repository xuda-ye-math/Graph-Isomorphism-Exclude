module

public import GIReduce.Bound.LogSquared.Series.Gather

@[expose] public section

/-!
# Conjugation tables from three scoped constraints per entry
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

def prepare : Dialogue F c w u (Cells H L.reps.length) :=
  .charge fee (matrix fun i j => impose D h fee (p.constraints D L a M v i j))

theorem prepare_exact (ok : Checks f (prepare D h fee p L a M v)) :
    entries ((prepare D h fee p L a M v).run f) = p.branch L a (entries M) v := by
  rw [prepare,Query.run]
  apply matrix_exact f _ _ _ ok
  intro i j hv
  rw [← p.constraints_exact D]
  exact (impose_trace D h fee f _).2.2.2 hv

theorem prepare_short : SmallCells s ((prepare D h fee p L a M v).run f) := by
  rw [prepare,Query.run]
  exact matrix_short f _ (fun i j => (impose_trace D h fee f _).2.2.1)

theorem prepare_bound (m : Meter) :
    m.cost f (prepare D h fee p L a M v) ≤ m.read fee 0 + L.reps.length^2*m.read (4*fee) 3 := by
  rw [prepare,Meter.charge]
  apply Nat.add_le_add_left
  apply matrix_bound
  intro i j
  have ht := impose_trace D h fee f (p.constraints D L a M v i j)
  exact m.bound f ht.1.le ht.2.1


end GI.LogSquared.Wide.Series
end
