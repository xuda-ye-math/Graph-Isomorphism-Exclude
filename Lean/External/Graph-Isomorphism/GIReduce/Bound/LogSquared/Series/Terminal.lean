module

public import GIReduce.Bound.LogSquared.Series.Impose

@[expose] public section

/-!
# At the top of the series only diagonal constraints remain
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

variable (M : Cells H n)

def terminal := impose D h fee (diagonalCells M)

theorem terminal_trace (hk : (⊤ : Subgroup H) ≤ ρ.toPerm.ker) :
    let Q := terminal D h fee M
    Q.localCost f = (n+1)*fee ∧ (Q.requests f).length ≤ n ∧
      Compact s (Q.run f) ∧ (Checks f Q → Exact (Q.run f) (Matches ρ (entries M))) := by
  have ht := impose_trace D h fee f (diagonalCells M)
  have hl : (diagonalCells M).length = n := by rw [diagonalCells,List.length_map,List.length_finRange]
  have he (i : Fin n) (g : H) : ρ.act i g = i :=
    (ρ.ker_iff_fixed _).mp (hk (Subgroup.mem_top g)) i
  refine ⟨ht.1.trans (by rw [hl]),ht.2.1.trans_eq hl,ht.2.2.1,
    fun ok => (ht.2.2.2 ok).trans ?_⟩
  ext g
  constructor
  · intro h i
    rw [he]
    exact h _ (List.mem_map.mpr ⟨i,List.mem_finRange i,rfl⟩)
  intro h z hz
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hz
  have hy := h i
  rw [he] at hy
  exact hy


end GI.LogSquared.Wide.Series
end
