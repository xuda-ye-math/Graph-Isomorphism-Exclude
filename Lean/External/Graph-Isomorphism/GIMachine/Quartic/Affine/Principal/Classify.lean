module

public import GIMachine.Quartic.Affine.Principal.Layer
public import GIMachine.Quartic.Affine.Principal.Inside

@[expose] public section

/-!
# Distinguishing the two active layer types

In a scalar section with unchanged center the derived subgroup test
on the ambient cover determines whether to retain the selected seed.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Principal

open Formula Image GI.Faithful GI.Vector.Affine
open GI.RAM.Quartic.Aligned.Common

section One

variable {p d m : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {M : GI.Vector.Affine.Frame.{0,0,0} p P d} (u : M.G →* Perm m)
    (K B : M.NormalNode) (t : B.Head)

def perfect (B U : M.NormalNode) :=
  U.group ≤ (B.derivedOver M.domain U M.gens M.generated).group

def activeCode :=
  letI := t.upper.included M.domain (B.derivedOver M.domain t.upper M.gens M.generated)
  if t.upper.group ≤ (B.derivedOver M.domain t.upper M.gens M.generated).group then
    true :: true :: (Driver.frame (gens u B) ++
      (Driver.frame (gens u t.upper) ++ (Codec.permutation m).put (u t.seed)))
  else true :: false :: (Driver.frame (gens u B) ++ gens u t.upper)

theorem active_eq (hb : B.group ≤ M.Scalars) (hu : t.upper.group ≤ K.group)
    (ha : ¬ t.upper.group ≤ M.Scalars)
    (hc : M.action.layerCenter t.upper.group = M.action.intertwiners ⊤) :
    layerCode u (Frame.activeLayer K B hb t hu ha hc) = activeCode u B t := by
  unfold Frame.activeLayer activeCode
  dsimp only
  split <;> rfl

end One

variable {α : Type} {Γ : Context α} {p d m : α → ℕ} [∀ a, Fact (p a).Prime]
    {P : α → Type} [∀ a, Fintype (P a)] [∀ a, DecidableEq (P a)]
    {M : ∀ a, GI.Vector.Affine.Frame.{0,0,0} (p a) (P a) (d a)}
    {u : ∀ a, (M a).G →* Perm (m a)} {x : ∀ a, Job (M a)}
    (v : ∀ a, Descent.View (M a) (u a)) (h : Data Γ u x)
    (B U : ∀ a, (M a).NormalNode)

include v h

theorem perfect_num
    (hb : PermList Γ (fun a => (B a).gens.map (u a)))
    (hu : PermList Γ (fun a => (U a).gens.map (u a))) :
    Num Γ (fun a => bit (perfect (M := M a) (B a) (U a))) := by
  let w := fun a => Nonprincipal.searchView (v a)
  have convert (L : ∀ a, List (M a).G) (hg : PermList Γ (fun a => (L a).map (u a))) :
      PermList Γ (fun a => (L a).map (w a).act) := by
    apply Word.congr hg
    intro a
    dsimp only [w]
    rw [Nonprincipal.search_act]
  have hw := Nonprincipal.derivedOver w (fun a => (M a).gens) (fun a => (M a).generated)
    B U h.degree (convert _ h.perms) (convert _ hb) (convert _ hu)
  exact Nonprincipal.included w U _ h.degree (convert _ hu) hw

theorem active_word (t : ∀ a, (B a).Head)
    (hb : PermList Γ (fun a => (B a).gens.map (u a)))
    (hu : PermList Γ (fun a => (t a).upper.gens.map (u a)))
    (hg : Scan.Table Γ (fun a => u a (t a).seed)) :
    Word Γ (fun a => activeCode (u a) (B a) (t a)) := by
  have hp := perfect_num v h B (fun a => (t a).upper) hb hu
  have h₁ := (Word.const Γ [true,true]).append
    ((Fields.frame_word hb).append ((Fields.frame_word hu).append hg))
  have h₀ := (Word.const Γ [true,false]).append ((Fields.frame_word hb).append hu)
  apply (Word.iteEq hp (Num.const Γ 1) h₁ h₀).congr
  intro a
  by_cases ht : perfect (M := M a) (B a) (t a).upper
  · simp only [activeCode,bit_true ht,↓reduceIte]
    rw [ite_eq_left (show (t a).upper.group ≤ _ from ht)]
    rfl
  · simp only [activeCode,bit_false ht,zero_ne_one,↓reduceIte]
    rw [ite_eq_right (show ¬ (t a).upper.group ≤ _ from ht)]
    rfl

end GI.RAM.First.Quartic.Inflation.Affine.Principal
