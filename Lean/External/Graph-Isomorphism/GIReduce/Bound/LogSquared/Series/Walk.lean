module

public import GIReduce.Bound.LogSquared.Series.Stage

@[expose] public section

/-!
# A uniform solver along a narrow chief series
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

open GI.ChiefStep
variable (main : GI.CFSG) (he : max GI.LogSquared.Models.orderPower 32 ≤ w+1)
    (r : Rates) (hd : 5 ≤ d)

def walk : {B : Subgroup H} → (C : Chain H s B) → C.narrow N → Solver F c w u B
  | _, .top, _ => fun _ _ M => terminal D h fee M
  | _, @Chain.step _ _ _ _ _ _ _ K tail, hs =>
    fun ρ hb M => stage D ρ h fee main he r hd K hs.1 (walk tail hs.2) hb M

variable {W A : ℕ} {m : Meter} {B : Subgroup H} (C : Chain H s B)
    (hs : C.narrow N) (budget : Reserve m r W fee A) (hw : N ≤ W)
    (hc : C.sizes.prod ≤ W^4)

include budget hw hc in
theorem metered :
    Metered f m s W A C.depth (coefficient C.sizes) (walk D h fee main he r hd C hs) := by
  have := D.finite
  induction C with
  | top =>
    intro n ρ hb M hn hn'
    have ht := terminal_trace D ρ h fee f M hb
    rw [Chain.depth,Chain.sizes,coefficient]
    exact ⟨((m.bound f ht.1.le ht.2.1).trans (budget.last hn')).trans (charge_start hn),
      ht.2.2.1,fun _ => ht.2.2.2⟩
  | step K tail ih =>
    obtain ⟨hr,ht⟩ := max_le_iff.mp ((Chain.step_mass K tail).trans hc)
    rw [Chain.step_coefficient,Chain.depth]
    intro n ρ hb M hn hn'
    exact stage_trace D ρ h fee f main he r hd K hs.1 _ hb M budget hw hn' hr
      (ih hs.2 ht) hn (coefficient_positive _)


end GI.LogSquared.Wide.Series
end
