module

public import Isomorphism.SingleExponential.Auxiliary.Forest.Patch

@[expose] public section

/-!
# Finding the first invariant insertion

Check the full orbit of each mask against the current vertices, then
check every pair of orbit entries for compatibility. The first passing
mask is the same one used by the mathematical refinement.
-/

noncomputable section
namespace GI.RAM.Auxiliary.SingleExponential.Adaptive.ForestRAM

open Formula First First.Image First.Quartic.Inflation Affine.Mixed
open GI.Auxiliary.SingleExponential.Recursion GI.Auxiliary.SingleExponential.Forest
open First.Quartic.LabelScheme First.Affine.Chart.Letters TreeWire
open scoped Classical

private theorem insertion_iff {q : Instance} (x : Frame history q) (r : Finset q.X) :
    (tree x).Insertion (group x) (Tree.orbit (group x) r) ↔
      (∀ a ∈ TreeOrder.orbit x r, ∃ p ∈ (tree x).active (group x), (tree x).Patch p a) ∧
      (∀ a ∈ TreeOrder.orbit x r, ∀ b ∈ TreeOrder.orbit x r, ∀ c ∈ a, c ∈ b → a ⊆ b ∨ b ⊆ a) := by
  rw [← TreeOrder.orbit_set]
  exact ⟨fun h => ⟨fun _ ha => h.patch _ (List.mem_toFinset.mpr ha),
    fun _ ha _ hb => h.laminar _ (List.mem_toFinset.mpr ha) _ (List.mem_toFinset.mpr hb)⟩,
    fun h => ⟨fun _ ha => h.1 _ (List.mem_toFinset.mp ha),
    fun _ ha _ hb => h.2 _ (List.mem_toFinset.mp ha) _ (List.mem_toFinset.mp hb)⟩⟩

namespace Input

variable {α : Type} {Γ : Context α} {q : α → Instance}
    {x : ∀ i, Frame history (q i)} (v : Input Γ x)
include v

theorem insertion (r : ∀ i, Finset (q i).X) (hr : Cover.Shown Γ (fun i => board (q i)) r) :
    Num Γ (fun i => bit ((tree (x i)).Insertion (group (x i)) (Tree.orbit (group (x i)) (r i)))) := by
  let l := fun i => TreeOrder.orbit (x i) (r i)
  let n := fun i => (l i).length
  let a := fun z : Σ i, Fin (n i) => (l z.1).get z.2
  let m := fun z : Σ i, Fin (n i) => n z.1
  let y := fun z : Σ i, Fin (m i) => q z.1.1
  have h := orbit q r hr x v.budget v.generators
  have ha := Archive.Visible.entries h
  have c := Archive.Visible.count h
  have t := every (l := l) (p := fun i b => ∃ p ∈ (tree (x i)).active (group (x i)),
    (tree (x i)).Patch p b) c ((v.liftFin n).located a ha)
  have f := nested y (fun z => a z.1) (fun z => (l z.1.1).get z.2) (ha.liftFin m)
    (Archive.Visible.entries (Archive.Visible.liftFin h n))
  have g := every (l := fun z : Σ i, Fin (n i) => l z.1)
    (p := fun z b => ∀ u ∈ a z, u ∈ b → a z ⊆ b ∨ b ⊆ a z) (c.liftFin n) f
  have d := every (l := l) (p := fun i b =>
    ∀ w ∈ l i, ∀ u ∈ b, u ∈ w → b ⊆ w ∨ w ⊆ b) c g
  exact (bit_and t d).congr fun _ => congrArg bit (propext (insertion_iff _ _).symm)

theorem masks : Cover.Roster Γ (fun i => board (q i)) (fun i => allMasks (q i)) :=
  Cover.enumerate v.degree v.budget

theorem seeds : Cover.Roster Γ (fun i => board (q i)) (fun i => Refine.seeds (x i) (tree (x i))) := by
  let n := fun i => (allMasks (q i)).length
  have t := (v.liftFin n).insertion (fun z => (allMasks (q z.1)).get z.2)
    (Archive.Visible.entries v.masks)
  exact Archive.Visible.filter v.masks (fun i r => decide
    ((tree (x i)).Insertion (group (x i)) (Tree.orbit (group (x i)) r)))
    (t.congr (fun _ => by simp only [decide_eq_true_eq]))

theorem advance : Word Γ (fun i => encode (q i) (Refine.advance (x i) (tree (x i)))) := by
  let P := fun i => Refine.seeds (x i) (tree (x i)) ≠ []
  refine cases_word (P := P) (nonempty v.seeds) ?_ ?_
  · let e := @Subtype.val α P
    let r := fun i : Subtype P => (Refine.seeds (x (e i)) (tree (x (e i)))).head i.property
    have w := v.reindex e
    have h := head w.seeds (fun i => i.property)
    have t := orbit (q ∘ e) r h (fun i => x (e i)) w.budget w.generators
    apply extend (q ∘ e) _ _ w.degree w.budget w.forest _ t
    intro i
    rw [Refine.advance,dite_eq_left i.property,TreeOrder.orbit_set]
    rfl
  apply (v.forest.reindex (@Subtype.val α (fun i => ¬P i))).congr
  intro i
  rw [Refine.advance,dite_eq_right i.property]
  rfl

theorem refine : Input Γ (fun i => Refine.frame (x i)) := by
  refine ⟨v.degree,v.budget,?_,v.generators⟩
  let s := fun i k => encode (q i) (Refine.state (x i) k)
  let n := fun i => 2 * (q i).degree
  have hn : Num Γ n := (Num.const _ 2).mul v.degree
  have hm := hn.add (Num.const _ 1)
  refine Word.iterate (v := s) v.forest hn ?_ (hm.add (hn.mul hm)) ?_
  · let Δ := (Γ.reindex (@Prod.fst α ℕ)).adjoin (fun z => s z.1 z.2)
    let y := fun z : α × ℕ => ({x z.1 with
      forest := Refine.state (x z.1) z.2
      valid := (Refine.free (x z.1) z.2).valid} : Frame history (q z.1))
    have h := v.pull (Δ := Δ) Prod.fst some (fun _ _ => rfl)
    have w : Input Δ y := ⟨h.degree,h.budget,Word.input Δ none,h.generators⟩
    exact w.advance
  intro i k _
  have ht := (Refine.state (x i) k).count
  unfold s
  rw [TreeWire.length]
  exact Nat.add_le_add (Nat.add_le_add_right ht _) (Nat.mul_le_mul_right _ ht)

end Input
end GI.RAM.Auxiliary.SingleExponential.Adaptive.ForestRAM
