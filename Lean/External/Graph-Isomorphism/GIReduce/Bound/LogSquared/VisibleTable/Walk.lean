module

public import GIReduce.Bound.LogSquared.VisibleTable.Terminal
public import GIReduce.Bound.LogSquared.VisibleTable.Stage

@[expose] public section

/-!
# Climbing from any lower endpoint containing the denominator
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
open Series GI.ChiefStep GI.Faithful.Ordinary.Table.Local
variable (ρ : RightAction H (Fin n)) (hi : μ.ker ≤ D.embed.range)
    (main : GI.CFSG) (he : max GI.LogSquared.Models.orderPower 32 ≤ w+1)
    (r : Rates) (hd : 5 ≤ d) (hk : d ≤ k)

def walk : {B : Subgroup H} → (C : Chain H s B) → (μ.comp D.embed).ker ≤ B →
    C.narrow N → Series.Solver F c w u B
  | _, .top, _, _ => fun _ _ M => terminal D h fee hi M
  | _, @Chain.step _ _ _ _ _ _ _ K tail, hj, hs =>
    fun ρ hb M => stage D h fee ρ hi main he r hd hk K hj hs.1
      (walk tail (hj.trans K.chief.strict.le) hs.2) hb M


variable {W A : ℕ} {meter : Meter} {B : Subgroup H} (C : Chain H s B)
    (hj : (μ.comp D.embed).ker ≤ B)
    (hs : C.narrow N) (budget : Reserve meter r W fee A) (hw : N ≤ W)
    (hc : C.sizes.prod ≤ W^4) (e : OneSided.Envelope R d N)

include budget hw hc e in
theorem metered :
    Metered f (μ.comp D.embed).ker meter s W A C.depth (coefficient C.sizes)
      (walk D h fee hi main he r hd hk C hj hs) := by
  have := D.finite
  induction C with
  | top =>
    intro n ρ hb M hn hn'
    have ht := terminal_trace D h fee f hi ρ M hb
    rw [Chain.depth,Chain.sizes,coefficient]
    exact ⟨((meter.bound f ht.1.le ht.2.1).trans (budget.last hn')).trans (charge_start hn),
      ht.2.2.1,fun hc => ht.2.2.2 hc.2⟩
  | step K tail ih =>
    obtain ⟨hr,ht⟩ := max_le_iff.mp ((Chain.step_mass K tail).trans hc)
    rw [Chain.step_coefficient,Chain.depth]
    intro n ρ hb M hn hn'
    exact stage_trace D h fee f ρ hi main he r hd hk K hj hs.1 _ hb M budget hw hn' hr
      (ih (hj.trans K.chief.strict.le) hs.2 ht) e hn (coefficient_positive _)

end GI.LogSquared.Wide.VisibleTable
end
