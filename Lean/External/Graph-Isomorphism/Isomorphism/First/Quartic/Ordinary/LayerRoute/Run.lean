module

public import Isomorphism.First.Quartic.Ordinary.LayerRoute.Send

@[expose] public section

/-!
# Replay for the exact classifier

A visible terminal answer finishes without taking a frame. A residual
answer dispatches to the appropriate single-question replay. Validity
of the service answer is not needed to reproduce the caller's bytes.
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

namespace GI.Quartic.OrdinaryRAM.Regular.Layers.Affine.Route

open GI.RAM GI.RAM.Formula GI.Faithful GI.Faithful.Ordinary
open GI.Faithful.Ordinary.Elementary GI.Quartic.Large.Linear
open scoped IsMulCommutative GI.Faithful.Layer.Slice

open GI.RAM.First.Image GI.RAM.First.Quartic.Inflation
open GI.RAM.First.Quartic.Inflation.Affine (Data)
open GI.RAM.First.Quartic.Inflation.Affine.TopOnly (Tests Pulls preserves)
open GI.RAM.First.Quartic.Inflation.Affine.Probe (Computes)

variable {α : Type} {Γ : Formula.Context α} {k : ℕ}
    {v : α → Site} {q : ∀ a, Leaf (v a) k}

theorem run (pull : Pulls) (s : LeafData Γ v q) (l : ∀ a, Trace (v a) k)
    (hl : ∀ a, (l a).follows (q a))
    (hw : Word Γ (fun a => (l a).input)) :
    Word Γ (fun a => (l a).output (q a)) := by
  let P := fun i => ∃ a, (task (v i) (q i)).screen.out = .inl a
  have ht : Num Γ (fun i => bit (P i)) := by
    apply Word.congr (s.screened.iteTop (Num.const Γ 0).ones (Num.const Γ 1).ones)
    intro i
    dsimp only
    by_cases hp : P i
    · rw [bit_true hp]
      obtain ⟨a,ha⟩ := hp
      rw [ha]
      rfl
    · rw [bit_false hp]
      cases he : (task (v i) (q i)).screen.out with
      | inl a => exact (hp ⟨a,he⟩).elim
      | inr b => rfl
  apply cases_word ht
  · let e := @Subtype.val α P
    choose a ha using fun i : {i // P i} => i.property
    apply solved (v := fun i => v (e i)) (q := fun i => q (e i)) (l := fun i => l (e i))
      (fun i => hl (e i)) (hw.reindex e) a ha
    apply ((s.reindex e).screened.drop (Num.const _ 1)).congr
    intro i
    dsimp only [e]
    rw [ha i]
    rfl
  · let e := @Subtype.val α fun i => ¬P i
    have hp (i : {i // ¬ P i}) :
        ∃ t, (task (v (e i)) (q (e i))).screen.out = .inr t := by
      cases he : (task (v (e i)) (q (e i))).screen.out with
      | inl a => exact (i.property ⟨a,he⟩).elim
      | inr b => exact ⟨b,rfl⟩
    choose t hat using hp
    exact remote (s.reindex e) (l := fun i => l (e i)) (fun i => hl (e i))
      (hw.reindex e) (fun i => (t i).1) (fun i => (t i).2) hat pull

theorem replay_of (probe : Computes) (test : Tests) (pull : Pulls) (k : ℕ) : Replay k := by
  intro α Γ v q f pre rem tail hv hq he _ hl stop hw
  let l := fun i => (⟨f i,pre i,rem i,tail i,stop i⟩ : Trace (v i) k)
  exact run pull (prepare (q := q) probe test hv hq he) l hl hw

end GI.Quartic.OrdinaryRAM.Regular.Layers.Affine.Route

