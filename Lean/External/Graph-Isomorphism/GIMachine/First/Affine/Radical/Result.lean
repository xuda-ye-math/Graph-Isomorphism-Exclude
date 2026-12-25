module

public import GIMachine.First.Affine.Radical.Step

@[expose] public section

/-!
# The bounded radical computation

The degree determines the iteration count and the frame bound. The
initial frame uses the ambient generators and two empty lists. After
the final pass, discard the common centralizer and keep the exact
ordered profile from the fixed radical algorithm.
-/

namespace GI.RAM.First.Affine.RadicalRun

open Formula GI.Tables GI.Tables.Fixed

variable {a : ℕ} (r : Rates) (aut : ∀ d, 5 ≤ d → Simple.ExceptionalAut.{0} d a)
    (hf : Atom.GeneralFinder) (hc : CentralizerComputer r aut)

theorem result_eq {d : ℕ} (hd : 5 ≤ d) (x : ImageTask d 10) :
    (result r aut hd x).toState = walk (locator r aut hd) x (rounds x.b) :=
  computed _ _

include hf hc in
theorem pass {α : Type} {Γ : Context α} {d : α → ℕ}
    (hd : ∀ i, 5 ≤ d i) (x : ∀ i, ImageTask (d i) 10) (j : α → ℕ) (h : Data Γ x)
    (hw : Word Γ (fun i => frame (walk (locator r aut (hd i)) (x i) (j i)))) :
    Word Γ (fun i => frame (walk (locator r aut (hd i)) (x i) (j i + 1))) := by
  have e := next_word (x := x) r aut hf hc hd
    (fun i => walk (locator r aut (hd i)) (x i) (j i)) h hw
  exact e.congr fun i => congrArg frame (walk_succ (locator r aut (hd i)) (x i) (j i)).symm

include hf hc in
theorem walk_word {α : Type} {Γ : Context α} {d : α → ℕ}
    (hd : ∀ i, 5 ≤ d i) (x : ∀ i, ImageTask (d i) 10) (h : Data Γ x) :
    Word Γ (fun i => frame (walk (locator r aut (hd i)) (x i) (rounds (x i).b))) := by
  let w := fun i j => frame (walk (locator r aut (hd i)) (x i) j)
  let Δ := (Γ.reindex (@Prod.fst α ℕ)).adjoin (fun z => w z.1 z.2)
  have data : Data Δ (fun z => x z.1) :=
    ⟨⟨h.size.pull Prod.fst some (fun _ _ => rfl),h.bound.pull Prod.fst some (fun _ _ => rfl),
      Word.pull h.ambient Prod.fst some (fun _ _ => rfl)⟩,
      h.degree.pull Prod.fst some (fun _ _ => rfl),h.measure.pull Prod.fst some (fun _ _ => rfl),
      h.scale.pull Prod.fst some (fun _ _ => rfl)⟩
  have old : Word Δ (fun z => w z.1 z.2) := Word.input Δ none
  have update := pass (Γ := Δ) (d := fun z => d z.1) r aut hf hc
    (fun z => hd z.1) (fun z => x z.1) Prod.snd data old
  exact Word.iterate (v := w) (start (a := a) h.toData) (rounds_num h.size) update
    (limit_num h.size) (fun i j hj => walk_bound (locator r aut (hd i)) (x i) j hj)

include hf hc in
theorem computer : RadicalComputer r aut where
  run hd x h := by
    have hw := walk_word r aut hf hc hd x h
    apply (separate h.size hw).2.congr
    intro i
    exact congrArg profile (result_eq r aut (hd i) (x i)).symm

end GI.RAM.First.Affine.RadicalRun
