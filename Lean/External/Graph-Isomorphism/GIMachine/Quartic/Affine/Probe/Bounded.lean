module

public import GIMachine.Quartic.Affine.Probe.Interface
public import GIMachine.Quartic.Affine.Nonprincipal.Direct.Stages
public import GIMachine.Quartic.Affine.Nonprincipal.Direct.Columns
public import GIMachine.Quartic.Affine.Change.Action
public import GIMachine.Quartic.Solvable.Evaluate.Affine
public import GIMachine.Quartic.Solvable.Inspect.Compare

@[expose] public section

/-!
# Exact overflow detection by a padded Schreier search

When the last stage has at most the cap many elements, all earlier and
later stages fit too. Otherwise the limited computation has the empty
list. This criterion also handles a zero cap.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Probe

open Formula Image GI.Faithful GI.Tables.Bounded GI.Sift
open GI.RAM.First.Affine.Chart

theorem overflow_iff {G X : Type} [Group G] [DecidableEq X]
    (ρ : RightAction G X) (v : X) (s : List G) (c : ℕ) :
    (Seed.limited ρ v s c c).length = 0 ↔ representatives ρ v s c = none := by
  rw [← not_not (a := (Seed.limited ρ v s c c).length = 0)]
  change ¬(Seed.limited ρ v s c c).length ≠ 0 ↔ _
  rw [Seed.limited_ne]
  constructor
  · intro bad
    cases he : representatives ρ v s c with
    | none => rfl
    | some R =>
      have hr := (representatives_valid he).1
      rw [representatives_stages he] at hr
      exact (bad hr).elim
  · intro he hs
    have hb (j : ℕ) : (stages ρ v s j).length ≤ c := by
      rw [← reached_card] at hs ⊢
      refine le_trans (Finset.card_le_card ?_) hs
      intro y hy
      obtain ⟨g,hg,rfl⟩ := (mem_reached ρ v s).mp hy
      by_contra miss
      exact hs.not_gt (strict_growth ρ v s (stages_inside _ _ _ _ _ hg) c miss)
    obtain ⟨R,hR⟩ := representatives_complete hb
    rw [he] at hR
    contradiction

variable {α : Type} {Γ : Context α} {m c : α → ℕ}
    {G X : α → Type} [∀ a, Group (G a)] [∀ a, DecidableEq (X a)]
    {ρ : ∀ a, RightAction (G a) (X a)} {v : ∀ a, X a}
    {u : ∀ a, G a →* Perm (m a)}

theorem overflow (s : ∀ a, List (G a)) (hm : Num Γ m) (hc : Num Γ c)
    (hs : PermList Γ (fun a => (s a).map (u a))) (he : Seed.Matches Γ ρ v u) :
    Num Γ (fun a => bit (representatives (ρ a) (v a) (s a) (c a) = none)) := by
  have h := Seed.limited_word ρ v u s hm hc hc hs he
  apply (bit_isZero h.count).congr
  intro a
  rw [List.length_map,overflow_iff]

end GI.RAM.First.Quartic.Inflation.Affine.Probe

/-!
# Comparing affine orbit points

The evaluator recovers the linear action and its cocycle on arbitrary
group words. Separation of the coordinate probes then suffices to test
equality in either orbit and membership of the specified target.
-/

namespace GI.RAM.First.Quartic.Inflation.Affine.Probe

open Formula Image GI.Faithful GI.Vector.Affine GI.Tables.Bounded
open GI.RAM.Quartic

variable {α : Type} {Γ : Context α} {p d m : α → ℕ} [∀ a, Fact (p a).Prime]
    {P : α → Type} [∀ a, Fintype (P a)]
    {M : ∀ a, GI.Vector.Affine.Frame.{0,0,0} (p a) (P a) (d a)}
    {u : ∀ a, (M a).G →* Perm (m a)} {x : ∀ a, Job (M a)}
    (h : Data Γ u x) (v : ∀ a, Descent.View (M a) (u a))
include h v

theorem move (y : ∀ a, (M a).V)
    (hy : Word Γ (fun a => Elimination.row (M a).coords.tests (y a)))
    (g : ∀ a, (M a).G) (hg : Scan.Table Γ (fun a => u a (g a))) :
    Word Γ (fun a => Elimination.row (M a).coords.tests
      ((x a).motion.act (y a) (g a))) := by
  obtain ⟨ha,hb⟩ := h.evaluate (fun a => (v a).faithful) g hg
  have ht := Change.on_vector h g y ha hy
  have hf : Word Γ (fun a => Elimination.row (M a).coords.tests ((x a).f (g a))) := hb
  apply (Elimination.sub_row h.prime ht (Elimination.neg_row h.prime hf)).congr
  intro a
  rw [sub_neg_eq_add]
  rfl

theorem compare (y : ∀ a, (M a).V)
    (hy : Word Γ (fun a => Elimination.row (M a).coords.tests (y a))) :
    GI.RAM.First.Affine.Chart.Seed.Matches Γ (fun a => (x a).motion) y u := by
  intro β Δ e r he g l hg hl
  have h' := h.pull (Δ := Δ) e r he
  have hw := move h' (fun z => v (e z)) (fun z => y (e z)) (hy.pull e r he)
  exact Inspect.equal (p := fun z => p (e z)) (V := fun z => (M (e z)).V)
    (fun z => (M (e z)).coords) _ _ (hw g hg) (hw l hl)

theorem test : Nonprincipal.Direct.Hits Γ (fun a => (x a).motion)
    (fun _ => 0) (fun a => (x a).target) u := by
  intro β Δ e r he g hg
  have h' := h.pull (Δ := Δ) e r he
  have z := Elimination.zero_row (p := fun z => p (e z)) (V := fun z => (M (e z)).V)
    (fun z => (M (e z)).coords.tests) h'.width
  have hw := move h' (fun z => v (e z)) (fun _ => 0) z g hg
  exact Inspect.equal (p := fun z => p (e z)) (V := fun z => (M (e z)).V)
    (fun z => (M (e z)).coords) _ _ hw h'.target

end GI.RAM.First.Quartic.Inflation.Affine.Probe
