module

public import GIMachine.Quartic.Affine.Nonprincipal.Fiber
public import GIMachine.Quartic.Affine.Nonprincipal.Correction
public import GIMachine.Quartic.Elimination.Lift

@[expose] public section

/-!
# Terminal translation branch of the nonprincipal search

Run the same additive pullback once per original generator on its
negative displacement, and once more on the requested target.
The resulting answer is shortened on the original ordered action.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Nonprincipal

open Formula Image GI.Faithful GI.Vector.Affine GI.FiniteAlgebra

variable {α : Type} {Γ : Context α} {p d m : α → ℕ} [∀ a, Fact (p a).Prime]
    {P : α → Type} [∀ a, Fintype (P a)] [∀ a, DecidableEq (P a)]
    {M : ∀ a, GI.Vector.Affine.Frame.{0,0,0} (p a) (P a) (d a)}
    {u : ∀ a, (M a).G →* Perm (m a)} {x : ∀ a, Job (M a)}
    (h : Data Γ u x) (v : ∀ a, Descent.View (M a) (u a))
    (ev : Evaluates) (J : ∀ a, Subgroup (M a).G)
    (s : ∀ a, List (M a).G) (hs : ∀ a, listGroup (s a) = J a)
    (hg : PermList Γ (fun a => (s a).map (u a)))

include h v ev hg

theorem negative :
    Word (Γ.bindFin fun a => (M a).gens.length) (fun z =>
      Solvable.reply ((u z.1).comp (J z.1).subtype)
        ((x z.1).translations (J z.1) (s z.1) (hs z.1)
          (-(x z.1).f ((M z.1).gens.get z.2)))) := by
  let k := fun a => (M a).gens.length
  let h' := h.liftFin k
  have hn := h'.offset Sigma.snd (Num.finIndex Γ k)
  exact fiber (M := fun z : Σ a, Fin (k a) => M z.1) h' (fun z => v z.1) ev
    (fun z => J z.1) (fun z => s z.1) (fun z => hs z.1) (hg.liftFin k)
    _ (GI.RAM.Quartic.Elimination.neg_row h'.prime hn)

theorem full :
    Word Γ (fun a => Solvable.reply (u a)
      (Correction.full (x a).f (M a).gens ((x a).translations (J a) (s a) (hs a))
        (x a).target)) :=
  corrected u J (fun a => (M a).gens) (fun a => (x a).f)
    (fun a => (x a).translations (J a) (s a) (hs a)) h.degree h.perms
    (negative h v ev J s hs hg) (fun a => (x a).target)
    (fiber h v ev J s hs hg _ h.target)

theorem byTranslations [∀ a, (J a).Normal] (hk : ∀ a, Kills (M a).action (J a))
    (hi : ∀ a, (M a).action.Simple) (g : ∀ a, (M a).G)
    (hmem : ∀ a, g a ∈ J a) (hne : ∀ a, (x a).f (g a) ≠ 0) :
    Word Γ (fun a => Solvable.reply (u a)
      ((x a).byTranslations (J a) (s a) (hs a) (hk a) (hi a) (hmem a) (hne a)).answer) := by
  unfold Job.byTranslations
  exact finish v x _ _ h.degree (full h v ev J s hs hg)

end GI.RAM.First.Quartic.Inflation.Affine.Nonprincipal
