module

public import Isomorphism.LogSquared.FrameRAM.StrataContinue

@[expose] public section

/-! # A charged second pass starting with a partial equalizer -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM.ListedPair.Strata

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.ShortRead
open GI.Faithful GI.FiniteAlgebra.Transport GI.Position GI.Position.Batches
open scoped _root_.Classical

open GI.LogSquared.Models GI.RAM.First.Affine.Chart
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.RAM.First.Quartic.LabelScheme GI.LogSquared.Wide.Wire.CoordinatePlay.PrefixRead
open Node
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
variable {α : Type} {Γ : Formula.Context α} {n : α → ℕ}
    {I S : α → Type} {T : ∀ i, I i → Type} [∀ i, Group (S i)]
    [∀ i j, Group (T i j)] [∀ i j, Fintype (T i j)] [∀ i j, DecidableEq (T i j)]

theorem bounded {I S : Type} {T : I → Type} [Group S] [∀ j, Group (T j)]
    [∀ j, Fintype (T j)] [∀ j, DecidableEq (T j)] {m : ℕ}
    (u : S →* Perm m) (hu : Function.Injective u)
    (s : CoverTable I) (f : ∀ j, S →* T j) (p : Option (GeneratorCoset (S × S))) (k : ℕ) :
    (Pullback.reply (Wreath.square u) (chain s f p k)).length ≤
      (Pullback.reply (Wreath.square u) (chain s f p 0)).length + room m := by
  cases k with
  | zero => exact Nat.le_add_right _ _
  | succ k =>
    apply le_trans _ (Nat.le_add_left _ _)
    apply compact
    intro z hz
    rw [chain] at hz
    split at hz
    · exact step_length _ u hu _ hz
    · contradiction

set_option maxHeartbeats 700000 in
theorem walk (u : ∀ i, S i →* Perm (n i)) (hu : ∀ i, Function.Injective (u i))
    (s : ∀ i, CoverTable (I i)) (f : ∀ i j, S i →* T i j)
    (p : ∀ i, Option (GeneratorCoset (S i × S i))) (hn : Num Γ n)
    (count : Num Γ (fun i => (s i).rows.length))
    (visible : ∀ {β : Type} {Δ : Formula.Context β} {e : β → α}, Inclusion Γ Δ e →
      ∀ j : ∀ i, Fin (s (e i)).rows.length, Num Δ (fun i => (j i).val) →
        Num Δ (fun i => Fintype.card (T (e i) ((s (e i)).rows.get (j i)))) ∧
        Seed.Matches Δ (fun i => test (f (e i) ((s (e i)).rows.get (j i))))
          (fun _ => 1) (fun i => u (e i)))
    (start : Word Γ (fun i => Pullback.reply (Wreath.square (u i)) (p i))) :
    Word Γ (fun i => Pullback.reply (Wreath.square (u i)) (listed (s i) (f i) (p i))) := by
  let k := fun i => (s i).rows.length
  let v := fun i j => Pullback.reply (Wreath.square (u i)) (chain (s i) (f i) (p i) j)
  let Δ := (Γ.bindFin k).adjoin (fun z => v z.1 z.2.val)
  have init : Word Γ (fun i => v i 0) :=
    start
  have inc : Inclusion Γ Δ Sigma.fst := ⟨some ∘ some,fun _ _ => rfl⟩
  obtain ⟨hy,hm⟩ := visible inc Sigma.snd ((Num.finIndex Γ k).pull id some (fun _ _ => rfl))
  have advance : Word Δ (fun z => v z.1 (z.2.val+1)) := by
    apply (filter (Γ := Δ) (S := fun z => S z.1) (T := fun z => T z.1 ((s z.1).rows.get z.2))
      (n := fun z => n z.1) (fun z => u z.1) (fun z => hu z.1)
      (fun z => f z.1 ((s z.1).rows.get z.2)) (hn.weaken inc) hy hm
      (fun z => chain (s z.1) (f z.1) (p z.1) z.2.val) (Word.input Δ none)).congr
    intro z
    unfold v
    rw [next]
  exact Word.iterateFin (v := v) init count advance (init.length.add (room_num hn))
    (fun i j _ => bounded (u i) (hu i) (s i) (f i) (p i) j)

end GI.LogSquared.FrameRAM.ListedPair.Strata
end
