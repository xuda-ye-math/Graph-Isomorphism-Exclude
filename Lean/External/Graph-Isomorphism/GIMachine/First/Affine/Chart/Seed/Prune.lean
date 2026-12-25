module

public import GIMachine.First.Atom.Probe.Orbit
public import GIMachine.First.Image.Conditional
public import GITheory.Bound.Layers.Lift

@[expose] public section

/-!
# Pruning by a comparison of two visible representatives

Equality of reached images can be decided without numbering the image
set. Each row counts earlier occurrences of its image. Keeping only
rows of count zero gives the exact ordered transversal.
-/

noncomputable section

namespace GI.RAM.First.Affine.Chart.Seed

open Formula Image Atom
open GI.Faithful (Perm)

section Count

variable {G X : Type} [Group G] (ρ : RightAction G X) (x : X)
    (l : List G) (i : Fin l.length)

def duplicates : ℕ :=
  ∑ j : Fin l.length, if j.val < i.val then
    bit (ρ.act x (l.get j) = ρ.act x (l.get i)) else 0

theorem duplicates_zero : duplicates ρ x l i = 0 ↔ Probe.Earlier ρ x l i := by
  rw [duplicates, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)]
  simp [Probe.Earlier]

end Count

variable {α : Type} {Γ : Context α} {n : α → ℕ} {G X : α → Type}
    [∀ i, Group (G i)] [∀ i, DecidableEq (X i)]
    (ρ : ∀ i, RightAction (G i) (X i)) (x : ∀ i, X i)
    (f : ∀ i, G i →* Perm (n i)) (l : ∀ i, List (G i))

abbrev Matches (Γ : Context α) (ρ : ∀ i, RightAction (G i) (X i))
    (x : ∀ i, X i) (f : ∀ i, G i →* Perm (n i)) : Prop :=
  ∀ {β : Type} (Δ : Context β) (e : β → α) (r : Γ.Key → Δ.Key),
    (∀ i z, Δ.val (r i) z = Γ.val i (e z)) →
    ∀ g h : ∀ z, G (e z), Scan.Table Δ (fun z => f (e z) (g z)) →
      Scan.Table Δ (fun z => f (e z) (h z)) →
      Num Δ (fun z => bit ((ρ (e z)).act (x (e z)) (g z) =
        (ρ (e z)).act (x (e z)) (h z)))

omit [∀ i, DecidableEq (X i)] in
theorem duplicates_num (hn : Num Γ n)
    (hl : PermList Γ (fun i => (l i).map (f i))) (hk : Matches Γ ρ x f) :
    Num (Γ.bindFin fun i => (l i).length)
      (fun z => duplicates (ρ z.1) (x z.1) (l z.1) z.2) := by
  let m := fun i => (l i).length
  let Δ := Γ.bindFin m
  let t := fun z : Σ i, Fin (m i) => m z.1
  have size := Probe.count (l := l) (f := fun i => f i) hl
  have entry := Probe.entries (l := l) (f := fun i => f i) hl hn
  have prev : Scan.Table (Δ.bindFin t) (fun z => f z.1.1 ((l z.1.1).get z.2)) := by
    apply Word.pull (Δ := Δ.bindFin t) entry (fun z => ⟨z.1.1,z.2⟩) (Option.map some)
    rintro (_ | i) z <;> rfl
  have eq := hk (Δ.bindFin t) (fun z => z.1.1) (fun i => some (some i))
    (fun _ _ => rfl) (fun z => (l z.1.1).get z.2) (fun z => (l z.1.1).get z.1.2)
    prev (entry.liftFin t)
  exact Num.sumFin (size.liftFin m) (f := fun z j =>
    if j.val < z.2.val then bit ((ρ z.1).act (x z.1) ((l z.1).get j) =
      (ρ z.1).act (x z.1) ((l z.1).get z.2)) else 0)
    ((Num.finIndex Δ t).iteLt ((Num.finIndex Γ m).liftFin t) eq (Num.const _ 0))

theorem prune (hn : Num Γ n)
    (hl : PermList Γ (fun i => (l i).map (f i))) (hk : Matches Γ ρ x f) :
    PermList Γ (fun i => (Sift.prune (ρ i) (x i) (l i)).map (f i)) := by
  have size := Probe.count (l := l) (f := fun i => f i) hl
  have entry := Probe.entries (l := l) (f := fun i => f i) hl hn
  have p : Num (Γ.bindFin fun i => (l i).length)
      (fun z => bit (Probe.Earlier (ρ z.1) (x z.1) (l z.1) z.2)) :=
    (bit_isZero (duplicates_num ρ x f l hn hl hk)).congr
      (fun z => congrArg bit (propext (duplicates_zero _ _ _ _)))
  have hr := Probe.singleIf (p := fun z => Probe.Earlier (ρ z.1) (x z.1) (l z.1) z.2)
    entry p
  apply Word.congr (Probe.tabTables (l := fun a i =>
    if Probe.Earlier (ρ a) (x a) (l a) i then [f a ((l a).get i)] else []) size hr)
  intro a
  simp only [Probe.prune_eq, List.map_flatten, List.map_ofFn, Function.comp_def, Probe.row]
  congr 3
  funext i
  split <;> rfl

end GI.RAM.First.Affine.Chart.Seed
