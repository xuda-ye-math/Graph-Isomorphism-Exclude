module

public import GIMachine.Quartic.Affine.Nonprincipal.Scan
public import GIMachine.Quartic.Affine.Nonprincipal.Packet
public import GIMachine.Quartic.Affine.Nonprincipal.Translate

@[expose] public section

/-!
# Tagged response of the first visible section

A successful translation search exports the shortened answer. A perfect
section exports the two ambient generator lists and its chosen atom,
each in a separate frame. The caller may append the original packet.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Nonprincipal

open Formula Image GI.Faithful GI.Vector.Affine
open GI.RAM.Quartic.Aligned.Common

section One

variable {p d m : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {M : GI.Vector.Affine.Frame.{0,0,0} p P d} {x : Job M} (u : M.G →* Perm m)

variable [DecidableEq P] (v : Descent.View M u)

def raw (x : Job M) (U : Search.Node M.G (Fintype.card P)) :=
  Correction.full x.f M.gens (x.translations U.group U.gens U.generated) x.target

def reduced (x : Job M) (U : Search.Node M.G (Fintype.card P)) :=
  (raw x U).map fun z => GeneratorCoset.mk ((view v).D.reduce z.generators) z.rep

theorem stop_bytes (hi : M.action.Simple) (hn : ¬ Principal M.action x.f)
    (B : Quiet x) (U : B.val.Head) (g : M.G) (hg : x.visible U.upper = some g) :
    dispatch u (x.stop hi hn B.val B.property U g hg) =
      if M.linearTest U.upper.gens then
        false :: Driver.frame (Solvable.reply u (reduced u v x U.upper))
      else
        true :: (Driver.frame ((Codec.permutation m).list.put (B.val.gens.map u)) ++
          (Driver.frame ((Codec.permutation m).list.put (U.upper.gens.map u)) ++
          Driver.frame ((Codec.permutation m).put (u U.seed)))) := by
  unfold Job.stop
  split <;> rfl

end One

variable {α : Type} {Γ : Context α} {p d m : α → ℕ} [∀ a, Fact (p a).Prime]
    {P : α → Type} [∀ a, Fintype (P a)] [∀ a, DecidableEq (P a)]
    {M : ∀ a, GI.Vector.Affine.Frame.{0,0,0} (p a) (P a) (d a)}
    {u : ∀ a, (M a).G →* Perm (m a)} {x : ∀ a, Job (M a)}
    (h : Data Γ u x) (v : ∀ a, Descent.View (M a) (u a)) (ev : Evaluates)
    (hi : ∀ a, (M a).action.Simple) (hn : ∀ a, ¬ Principal (M a).action (x a).f)

include h v ev

theorem reduced_word (U : ∀ a, Search.Node (M a).G (Fintype.card (P a)))
    (hu : PermList Γ (fun a => (U a).gens.map (u a))) :
    Word Γ (fun a => Solvable.reply (u a) (reduced (u a) (v a) (x a) (U a))) := by
  have hr : Word Γ (fun a => Solvable.reply (view (v a)).act (raw (x a) (U a))) := by
    apply Word.congr (full h v ev (fun a => (U a).group) (fun a => (U a).gens)
      (fun a => (U a).generated) hu)
    intro a
    simp only [view_act]
    rfl
  apply Word.congr (shorten (fun a => view (v a)) (fun a => raw (x a) (U a)) h.degree hr)
  intro a
  simp only [view_act]
  rfl

theorem first_word :
    Word Γ (fun a => dispatch (u a) ((x a).first (hi a) (hn a)).out) := by
  let B := fun a => last (x a) (hi a) (hn a)
  let U := fun a => nextHead (x a) (hn a) (B a)
  have hb := last_word h v ev hi hn
  obtain ⟨hu,ha⟩ := nextHead_word h v hn B hb
  have ht := (tests h v ev (fun a => (U a).upper) hu).2
  have hr := reduced_word h v ev (fun a => (U a).upper) hu
  have yes := (Word.bit Γ false).append (Fields.frame_word hr)
  have no := (Word.bit Γ true).append ((Fields.frame_word hb).append
    ((Fields.frame_word hu).append (Fields.frame_word ha)))
  apply Word.congr (Word.iteEq ht (Num.const Γ 1) yes no)
  intro a
  obtain ⟨g,hg,he⟩ := first_out (x a) (hi a) (hn a)
  dsimp only
  rw [he,stop_bytes (u a) (v a)]
  simp only [bit_eq]
  rfl

end GI.RAM.First.Quartic.Inflation.Affine.Nonprincipal
