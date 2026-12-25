module

public import GIMachine.First.Quartic.Projection.Inflation.Affine.Probe
public import GIMachine.Quartic.Affine.Nonunit.Result

@[expose] public section

/-!
# Computing the exact affine decision

The first nonzero radical row determines a cyclic submodule. An
empty scan certifies semisimplicity, in which case the commutant
routine either gives a kernel cut or certifies simplicity.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Data

open Formula GI.Faithful GI.Vector.Affine GI.RAM.Quartic

variable {α : Type} {Γ : Context α} {p d m : α → ℕ} [∀ a, Fact (p a).Prime]
    {P : α → Type} [∀ a, Fintype (P a)]
    {M : ∀ a, GI.Vector.Affine.Frame.{0,0,0} (p a) (P a) (d a)}
    {u : ∀ a, (M a).G →* Perm (m a)} {x : ∀ a, Job (M a)}
    (h : Data Γ u x)

include h

theorem select (tw : Nonunit.Twist) (hn : ∀ a, 0 < (M a).dimension) :
    Word Γ (fun a => decision (M a) ((M a).select (hn a))) := by
  apply Nonunit.by_result (p := p) (V := fun a => (M a).action.operators)
    (fun a => probe (M a)) h.probe_word
  · intro β e he
    apply ((h.reindex e).fromSemisimple tw (fun b => hn (e b))
      (fun b => probe_none (M (e b)) (he b))).congr
    intro b
    rw [select_none _ _ (he b)]
  · intro β e T he ht
    have hz := fun b => probe_some (M (e b)) (he b)
    have hw := (h.reindex e).fromRadical T (fun b => (hz b).1) (fun b => (hz b).2) ht
    apply ((Word.bit _ true).append hw).congr
    intro b
    rw [select_some _ _ (he b)]
    rfl

end GI.RAM.First.Quartic.Inflation.Affine.Data
