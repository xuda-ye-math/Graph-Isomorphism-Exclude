module

public import GIMachine.First.Quartic.Radical.Step

@[expose] public section

/-!
# The full radical profile in the quartic table solver

Iterate on the three counted lists exactly as many times as in the
mathematical algorithm. The frame bound depends on the action degree
alone. Discard the common centralizer and keep the ordered base and
columns selected by the walk.
-/

namespace GI.RAM.First.Quartic

open Formula GI.Tables GI.Tables.Fixed GI.RAM.First.Affine.RadicalRun

variable (r : Rates) {α : Type} {Γ : Context α} {d : α → ℕ}
    (hd : ∀ i, 5 ≤ d i) (x : ∀ i, ImageTask (d i) 10) (h : Affine.Data Γ x)
    (hP : Num Γ (fun i => GI.Quartic.requestScale (d i)))

include hd h hP

theorem walk_word :
    Word Γ (fun i => frame (walk (Fixed.Quartic.locator r (d i)) (x i) (rounds (x i).b))) := by
  let B := fun i j => walk (Fixed.Quartic.locator r (d i)) (x i) j
  let w := fun i j => frame (B i j)
  let Δ := (Γ.reindex (@Prod.fst α ℕ)).adjoin (fun z => w z.1 z.2)
  have data : Affine.Data Δ (fun z => x z.1) :=
    ⟨⟨h.size.pull Prod.fst some (fun _ _ => rfl),h.bound.pull Prod.fst some (fun _ _ => rfl),
      Word.pull h.ambient Prod.fst some (fun _ _ => rfl)⟩,
      h.degree.pull Prod.fst some (fun _ _ => rfl),h.measure.pull Prod.fst some (fun _ _ => rfl),
      h.scale.pull Prod.fst some (fun _ _ => rfl)⟩
  have hp : Num Δ (fun z => GI.Quartic.requestScale (d z.1)) :=
    hP.pull Prod.fst some (fun _ _ => rfl)
  have old : Word Δ (fun z => w z.1 z.2) := Word.input Δ none
  have update := Walk.transition (Γ := Δ) (d := fun z => d z.1) r
    (fun z => hd z.1) (fun z => B z.1 z.2) data hp old
  have init : Word Γ (fun i => w i 0) :=
    restart_word h.toData (Image.Data.bottom Γ x)
  refine Word.iterate (v := w) init (rounds_num h.size) (update.congr ?_)
    (limit_num h.size) (fun i j hj => walk_bound (Fixed.Quartic.locator r (d i)) (x i) j hj)
  intro z
  exact congrArg frame (walk_succ (Fixed.Quartic.locator r (d z.1)) (x z.1) z.2).symm

theorem radical_word :
    Word Γ (fun i => Affine.profile (Fixed.Quartic.prepare r (x i)).z.toState) := by
  let s := fun i => walk (Fixed.Quartic.locator (Fixed.Quartic.splitRates r) (d i))
    (x i) (rounds (x i).b)
  have hw := walk_word (Fixed.Quartic.splitRates r) hd x h hP
  have hp : Word Γ (fun i => Affine.profile (s i)) :=
    (Affine.Refine.split_node (U := fun i => (s i).current) h.size hw).2
  apply hp.congr
  intro i
  rw [Fixed.Quartic.prepare_result]
  exact congrArg Affine.profile (computed (Fixed.Quartic.locator (Fixed.Quartic.splitRates r) (d i)) (x i)).symm

end GI.RAM.First.Quartic
