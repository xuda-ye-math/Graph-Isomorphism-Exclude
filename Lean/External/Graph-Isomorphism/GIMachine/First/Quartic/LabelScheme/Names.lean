module

public import GIMachine.First.Quartic.LabelScheme.Schreier
public import GIReduce.Table.Label.Stabilize

@[expose] public section

/-!
# Names from bounded Schreier searches

Only an upper bound for the stopping stage has to be supplied in unary.
After the mathematical stopping stage, the ordered transversal remains
unchanged. This also preserves the order of the resulting generators.
-/

noncomputable section

namespace GI.RAM.First.Quartic.LabelScheme

open GI.Tables GI.Tables.Label GI.Tables.Fixed Formula Image
open GI.Faithful (Numbered)
open Affine.Chart

variable {α : Type} {Γ : Context α} {s d n : α → ℕ}
    {G H : α → Type} [∀ i, Group (G i)] [∀ i, Group (H i)]
    {R : ∀ i, Numbered (d i) (s i) (G i)} {S : ∀ i, Scope (R i) (H i)}
    {M T : ∀ i, Subgroup (H i)}

def Gen (Γ : Context α) {d s : α → ℕ}
    {H : α → Type} [∀ i, Group (H i)] (P : ∀ i, Numbered (d i) (s i) (H i))
    (l : ∀ i, List (H i)) :=
  PermList Γ (fun i => (l i).map (P i).action)

namespace Gen

variable {P : ∀ i, Numbered (d i) (s i) (H i)}
    {l k : ∀ i, List (H i)}

theorem length (h : Gen Γ P l) : Num Γ (fun i => (l i).length) :=
  (PermList.count h).congr (fun _ => List.length_map _)

theorem pull {β : Type} {Δ : Context β} (h : Gen Γ P l) (e : β → α)
    (r : Γ.Key → Δ.Key) (hr : ∀ i z, Δ.val (r i) z = Γ.val i (e z)) :
    Gen Δ (fun z => P (e z)) (fun z => l (e z)) := Word.pull h e r hr

theorem compress (h : Gen Γ P l) (hs : Num Γ s) :
    Gen Γ P (fun i => Fibers.compress (P i) (l i)) := by
  apply Word.congr (PermList.compressed h hs)
  intro i
  simp only [Fibers.compress_map]

theorem append (hl : Gen Γ P l) (hk : Gen Γ P k) : Gen Γ P (fun i => l i ++ k i) := by
  apply Word.congr (PermList.append hl hk)
  intro i
  simp only [List.map_append]

theorem join {a : ∀ i, Name (M i)} {b : ∀ i, Name (T i)}
    (ha : Gen Γ (fun i => (S i).base) (fun i => (a i).gens))
    (hb : Gen Γ (fun i => (S i).base) (fun i => (b i).gens))
    (hs : Num Γ s) :
    Gen Γ (fun i => (S i).base) (fun i => ((a i).join (S i) (b i)).gens) :=
  (ha.append hb).compress hs

end Gen

namespace Search

open GI.Sift

theorem stable {J X : Type} [Group J] [DecidableEq X]
    {L : Subgroup J} {a : Name L} {τ : RightAction J X}
    {x : X} {c u : ℕ} (hc : Capped a τ x c) (hu : c ≤ u) :
    stages τ x a.gens c = stages τ x a.gens u := by
  apply Image.stable τ x a.gens _ hu
  rw [← reached_card, ← reached_card]
  apply Finset.card_le_card
  intro y hy
  obtain ⟨g,hg,rfl⟩ := (mem_reached _ _ _).mp hy
  exact (mem_reached _ _ _).mpr
    (hc.transversal.complete _ (stages_inside τ x a.gens _ _ hg))

variable {X : α → Type} [∀ i, DecidableEq (X i)]
    {τ : ∀ i, RightAction (H i) (X i)} {x : ∀ i, X i}
    {u c : α → ℕ} {a : ∀ i, Name (M i)}
    (hc : ∀ i, Capped (a i) (τ i) (x i) (c i)) (hu : ∀ i, c i ≤ u i)
    (hm : Seed.Matches Γ τ x (fun i => (S i).base.action))
    (hs : Num Γ s) (hw : Num Γ u)
    (ha : Gen Γ (fun i => (S i).base) (fun i => (a i).gens))

include hc hu hm hs hw ha

theorem reps :
    Gen Γ (fun i => (S i).base) (fun i => stages (τ i) (x i) (a i).gens (c i)) := by
  have h := Seed.stages τ x (fun i => (S i).base.action) (fun i => (a i).gens) hs hw ha (by
    intro i
    rw [← reached_card]
    exact (hc i _).trans (hu i)) hm
  apply Word.congr h
  intro i
  simp only [stable (hc i) (hu i)]

theorem stabilize :
    Gen Γ (fun i => (S i).base) (fun i => ((hc i).stabilize (S i)).gens) := by
  have hr := reps hc hu hm hs hw ha
  apply Gen.compress _ hs
  exact Schreier.list (ρ := τ) (x := x) (f := fun i => (S i).base.action) hm hs
    (fun i => stages (τ i) (x i) (a i).gens (c i)) hr (fun i => (a i).gens) ha

end Search

end GI.RAM.First.Quartic.LabelScheme
