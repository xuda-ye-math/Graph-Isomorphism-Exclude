module

public import GIReduce.Bound.LogSquared.VisibleTable.Impose

@[expose] public section

/-!
# The top subgroup only requires diagonal cells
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
variable (ρ : RightAction H (Fin n))
variable (M : Cells H n)

def terminal := impose D h fee hi (diagonalCells M)

theorem terminal_trace (hk : (⊤ : Subgroup H) ≤ ρ.toPerm.ker) :
    let Q := terminal D h fee hi M
    Q.localCost f = (n+1)*fee ∧ (Q.requests f).length ≤ n ∧
      Compact s (Q.run f) ∧ (Row.Rows (μ.comp D.embed).ker M → Checks f Q → Exact (Q.run f) (Matches ρ (entries M))) := by
  have ht := impose_trace D h fee f hi (diagonalCells M)
  have hl : (diagonalCells M).length = n := by rw [diagonalCells,List.length_map,List.length_finRange]
  have he (i : Fin n) (g : H) : ρ.act i g = i :=
    (ρ.ker_iff_fixed _).mp (hk (Subgroup.mem_top g)) i
  refine ⟨ht.1.trans (by rw [hl]),ht.2.1.trans_eq hl,ht.2.2.1,
    fun hv ok => (ht.2.2.2 (fun z hz => by
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp hz
      exact hv i i) ok).trans ?_⟩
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

end GI.LogSquared.Wide.VisibleTable
end
