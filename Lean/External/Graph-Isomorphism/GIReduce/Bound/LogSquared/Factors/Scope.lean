module

public import GIReduce.Bound.LogSquared.Factors.Trace
public import GIReduce.Bound.LogSquared.Wide.SplitTable

@[expose] public section

/-!
# The permuted-power route inside an arbitrary stabilizer

Subgroup inclusion preserves the original projections. The relation
list is empty, since the stabilizer embeds in the original group.
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Factors
open GI.Bound GI.Faithful GI.Faithful.Ordinary GI.Tables
open GI.Faithful.Ordinary.Table.Local
variable {d w u N t s : ℕ} {j : Internal d} {c : Rules} {F : Frame j}
    {G : Type} [Group G] {R : Numbered d s G} (S : Split R)
open GI.Tables.Fixed GI.Vector.Homogeneous.Terminal
variable {H : Type} [Group H] {n k : ℕ} {τ : RightAction H (Fin k)}
    (D : Scope R H) (ρ : RightAction H (Fin n))

abbrev image := (MonoidHom.id G).comp D.embed

theorem trivial : (image D).ker = ⊥ := D.embed.ker_eq_bot D.inverse.injective

theorem empty : listGroup ([] : List H) = (image D).ker := by
  rw [trivial]
  simp [listGroup]

theorem kernel : (image D).ker ≤ ρ.toPerm.ker := by rw [trivial]; exact bot_le

theorem stable (M : Cells H n) : Row.Rows (image D).ker M := by
  rw [trivial]
  intro i j g a hg ha
  rwa [Subgroup.mem_bot.mp ha,one_mul]

variable {S} {a b : ℕ} (h : SplitFrame.Fits S F c w u N (Wide.width d w))
    (P : Star.Flags.Parts τ)
    {T : Type} [Group T] [Finite T] [IsSimpleGroup T] [Group.IsPerfect T]
    (main : GI.CFSG) (hc : P.Copies ρ T) (ha : ¬ Simple.NaturalAlternating T)
    (hn : 0 < n) (ht : (ρ.comap (P.part Finset.univ).subtype).Transitive)
    (hb : CFSG.Scale.outerPower+1 ≤ b)
    (he : max GI.LogSquared.Models.orderPower 32 ≤ w+1) (hp : 40008 ≤ a)
    (M : Cells H n) (f : Inputs F c w u)

def power : Dialogue F c w u (Answer H) :=
  Gate.send h.cap (P.cataloguePower ρ D.base ((SplitFrame.port h).pull D.embed)
    main hc ha (kernel D τ) (kernel D ρ) [] (empty D) hn ht hb he hp M)

theorem trace :
    let Q := power D ρ h P main hc ha hn ht hb he hp M
    (Q.requests f).length ≤ (n+2)^Star.routePower a b ∧ Compact s (Q.run f) ∧
      (Rectangle (entries M) → Checks f Q → Exact (Q.run f) (Matches ρ (entries M))) := by
  let Z := P.cataloguePower ρ D.base ((SplitFrame.port h).pull D.embed)
    main hc ha (kernel D τ) (kernel D ρ) [] (empty D) hn ht hb he hp M
  obtain ⟨budget,short⟩ := P.catalogue_trace ρ D.base ((SplitFrame.port h).pull D.embed)
    main hc ha (kernel D τ) (kernel D ρ) [] (empty D) hn ht hb he hp M (Gate.replies h.cap f)
  obtain ⟨bound,good⟩ := Gate.trace h.cap f Z ((d+2)^(w+1)) s ((n+2)^Star.routePower a b) budget
  refine ⟨bound,?_,?_⟩
  · rw [power,Gate.run h.cap f Z]
    exact short
  intro hm ok
  rw [power,Gate.run h.cap f Z]
  exact (P.catalogue_rate ρ D.base ((SplitFrame.port h).pull D.embed)
    main hc ha (kernel D τ) (kernel D ρ) [] (empty D) hn ht hb he hp M
    (Gate.replies h.cap f) hm (stable D M)).2.2 (good ok)

end GI.LogSquared.Wide.Factors
end
