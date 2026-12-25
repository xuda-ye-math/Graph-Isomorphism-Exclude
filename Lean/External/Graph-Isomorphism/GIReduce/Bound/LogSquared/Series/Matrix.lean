module

public import GIReduce.Bound.LogSquared.Series.Meter

@[expose] public section

/-!
# Tabulation on a square of row indices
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

variable (call : Fin n → Fin n → Dialogue F c w u (Answer H))

def matrix : Dialogue F c w u (Cells H n) :=
  (Collect.fill none (fun ij => call ij.1 ij.2) (GI.Tables.Layer.pairs n)).bind fun a =>
    .done fun i j => a (i,j)

omit [Group H] in
theorem matrix_apply (i j : Fin n) : (matrix call).run f i j = (call i j).run f := by
  rw [matrix,Query.run_bind,Query.run,Collect.at_index _ _ _ _ (GI.Tables.Layer.pairs_mem i j)]

omit [Group H] in
theorem matrix_bound (m : Meter) {a : ℕ} (hb : ∀ i j, m.cost f (call i j) ≤ a) :
    m.cost f (matrix call) ≤ n^2*a := by
  rw [matrix,Meter.bind,Meter.done,Nat.add_zero,← GI.Tables.Layer.pairs_length]
  exact m.fill f _ _ _ (fun ij => hb ij.1 ij.2)

theorem matrix_exact (T : Table H (Fin n))
    (he : ∀ i j, Checks f (call i j) → Exact ((call i j).run f) (T i j))
    (ok : Checks f (matrix call)) : entries ((matrix call).run f) = T := by
  funext i j
  rw [entries,matrix_apply]
  apply he
  intro q hq
  apply ok
  rw [matrix,Query.requests_bind,Query.requests,List.append_nil,Collect.requests]
  exact List.mem_flatMap.mpr ⟨(i,j),GI.Tables.Layer.pairs_mem i j,hq⟩

omit [Group H] in
theorem matrix_short (hs : ∀ i j, Compact s ((call i j).run f)) :
    SmallCells s ((matrix call).run f) := by
  intro i j
  rw [matrix_apply]
  exact hs i j


end GI.LogSquared.Wide.Series
end
