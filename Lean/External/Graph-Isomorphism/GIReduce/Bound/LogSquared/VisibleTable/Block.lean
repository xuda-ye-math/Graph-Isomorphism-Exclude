module

public import GIReduce.Bound.LogSquared.Hierarchy.Solve
public import GIReduce.Bound.LogSquared.VisibleTable.Transport

@[expose] public section

/-!
# All pairs of a primitive block layer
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
open Series GI.Faithful.Ordinary.Table.Local
variable (hi : μ.ker ≤ D.embed.range)
    (main : GI.CFSG) (he : max GI.LogSquared.Models.orderPower 32 ≤ w+1)
    (r : Rates) (hd : 5 ≤ d) (hk : d ≤ k)
variable {ρ : RightAction H (Fin n)} {τ : RightAction H (Fin m)}
    (hf : (μ.comp D.embed).ker ≤ ρ.toPerm.ker)
    (p : Layer ρ τ) (hp : ∀ a, (p.children a).action.Primitive)
    (hn : n ≤ N) (M : Cells H n)

def block (a : Fin m) (v : H) : Dialogue F c w u (Answer H) :=
  carry D h fee hi main he r hd hk ⟨n,m,ρ,τ,p,a,v,M⟩ hf (hp a) ((p.count_le a).trans hn)

def pair := align D fee (σ := τ) (block D h fee hi main he r hd hk hf p hp hn M)

theorem pair_trace (env : OneSided.Envelope R d N) (meter : Meter) (a b : Fin m) :
    Report f meter s (Hierarchy.pairPrice meter r N fee)
      (pair D h fee hi main he r hd hk hf p hp hn M a b)
      (Compatible ρ (entries M) ∧ Row.Rows (μ.comp D.embed).ker M) (p.table (entries M) a b) := by
  apply align_trace D fee f p _ _ a b
  intro i v
  exact carry_trace D h fee f hi main he r hd hk ⟨n,m,ρ,τ,p,i,v,M⟩ hf (hp i)
    ((p.count_le i).trans hn) env meter

end GI.LogSquared.Wide.VisibleTable
end
