module

public import Isomorphism.First.Quartic.Projection.Cyclic.Visible
public import Isomorphism.First.Quartic.Projection.Cyclic.Loop
public import Isomorphism.First.Quartic.Projection.Cyclic.Compile

@[expose] public section

/-!
# From the listed solver to all power comparisons

Each iteration receives the still correlated pair coset from the
preceding test. Its payload has the same source degree at every
level. The first projection is made only after the final comparison.
-/

namespace GI.RAM.QuarticProjection.Cyclic

open GI.Faithful Formula

abbrev Evaluate : Prop :=
  ∀ {α : Type} {Γ : Context α} (M : α → Listed.Model) (p : ∀ a, (M a).Pair),
    Listed.Visible Γ M → Word Γ (fun a => (M a).coset (p a)) →
    Word Γ (fun a => (M a).answer ((M a).run (p a)).answer)

variable {α : Type} {Γ : Context α} {d j N : α → ℕ} {t : ∀ a, TopQuestion (d a)}

theorem compare (run : Evaluate) (h : Word Γ (fun a => capped (N a) (t a)))
    (hf : ∀ a, FitsPowers (N a) (t a)) (hj : Num Γ j)
    (hi : ∀ a, j a < iterations (t a))
    (hr : Word Γ (fun a => pairs (t a) ((t a).checkLevels (j a)))) :
    Word Γ (fun a => pairs (t a) ((t a).checkLevels (j a+1))) := by
  let M := fun a => model (t a) (j a+1)
  let r : ∀ a, GI.Position.Equalizer.Report ((M a).S × (M a).S) :=
    fun a => (t a).checkLevels (j a)
  have v : Listed.Visible Γ M := visible (t := t) (N := N) h hf
    (hj.add (Num.const Γ 1)) (fun a => Nat.succ_pos (j a)) hi
  have arg := argument_word M r v.hn hr
  have ans := run M (fun a => argument (M a) (r a)) v arg
  exact filterPairs M r v.hn hr ans

theorem result (run : Evaluate) (h : Word Γ (fun a => capped (N a) (t a)))
    (hf : ∀ a, FitsPowers (N a) (t a)) :
    Word Γ (fun a => ShortRead.Second.answer (t a) (t a).byPowers) := by
  apply iterate (N := N) (t := t) h hf
  intro β Δ e j
  exact compare (t := fun b => t (e b)) (N := fun b => N (e b)) (j := j) run

theorem output_word (run : Evaluate) : Word ports output :=
  result (N := fun x : Request => x.val.N) (t := fun x => x.val.t)
    run (Word.input ports ()) (fun x => x.property)

theorem realize (run : Evaluate) (k e : ℕ) : Nonempty (PowersProgram k e) :=
  assemble k e (output_word run)

end GI.RAM.QuarticProjection.Cyclic
