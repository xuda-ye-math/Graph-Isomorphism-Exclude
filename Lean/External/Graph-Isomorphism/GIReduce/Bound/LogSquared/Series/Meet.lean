module

public import GIReduce.Bound.LogSquared.Factors.Mass

@[expose] public section

/-!
# A binary intersection inside the current stabilizer

The empty relation list suffices because the scope is injective.
The local charge is separate from the possible recursive request.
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

variable (a b : Answer H)

theorem stable : Stable (Factors.image D).ker (GeneratorCoset.interpret a).solutions := by
  rw [Factors.trivial]
  intro g u hg hu
  rwa [Subgroup.mem_bot.mp hu,one_mul]

def meet : Dialogue F c w u (Answer H) :=
  .charge fee (Gate.send h.fits.cap
    (Star.meet D.base [] (Factors.empty D) ((SplitFrame.port h.fits).pull D.embed) a b))

theorem meet_trace :
    let Q := meet D h fee a b
    Q.localCost f = fee ∧ (Q.requests f).length ≤ 1 ∧ Compact s (Q.run f) ∧
      (Checks f Q → Exact (Q.run f)
        ((GeneratorCoset.interpret a).solutions ∩ (GeneratorCoset.interpret b).solutions)) := by
  let P := (SplitFrame.port h.fits).pull D.embed
  let g := Gate.replies h.fits.cap f
  let q := Star.meet D.base [] (Factors.empty D) P a b
  have hb := Star.meet_budget D.base [] (Factors.empty D) P a b g
    (Nat.one_le_pow _ _ (Nat.succ_pos _))
  have hz : q.localCost g = 0 :=
    ((SplitFrame.noSurcharge h.fits).pull D.embed).common _ _ _ _ _ _ _
  obtain ⟨hl,hv⟩ := Gate.trace h.fits.cap f q _ _ _ hb
  change fee + (Gate.send h.fits.cap q).localCost f = fee ∧
    _ ∧ Compact s ((Gate.send h.fits.cap q).run f) ∧
      (Checks f (Gate.send h.fits.cap q) → Exact ((Gate.send h.fits.cap q).run f) _)
  rw [Gate.cost h.fits.cap f q,Gate.run h.fits.cap f q,show q.localCost (Gate.replies h.fits.cap f) = 0 from hz,Nat.add_zero]
  exact ⟨rfl,hl,Star.meet_size D.base [] (Factors.empty D) P a b g,fun ok =>
    Star.meet_exact D.base [] (Factors.empty D) P a b g (stable D a) (stable D b) (hv ok)⟩


end GI.LogSquared.Wide.Series
end
