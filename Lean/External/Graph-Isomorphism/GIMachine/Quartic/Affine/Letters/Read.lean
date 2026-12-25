module

public import GIMachine.Quartic.Affine.Letters.Search
public import GITheory.Bound.Layers.Orbit
public import GIMachine.First.Quartic.Projection.Cyclic.Merge
public import GIMachine.First.Quartic.Projection.Inflation.Solvable.Reply

@[expose] public section

/-!
# Reading and filtering the breadth-first enumeration

Equality of two group elements is equality of their permutations.
A visible upper bound on the size of the image suffices to recover
the original ordered traversal, since padding adds no new elements.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Letters

open Formula Image Atom GI.Faithful
open GI.RAM.First.Affine.Chart GI.RAM.QuarticProjection

variable {α : Type} {Γ : Context α} {n b : α → ℕ} {G : α → Type} [∀ a, Group (G a)]
    (u : ∀ a, G a →* Perm (n a)) (s : ∀ a, List (G a))

theorem regular (hn : Num Γ n) (hu : ∀ a, Function.Injective (u a)) :
    Seed.Matches Γ (fun a => Service.right (G a)) (fun _ => 1) u := by
  intro β Δ e r hr x y hx hy
  apply (bit_isZero (hx.distance_num hy (hn.pull e r hr))).congr
  intro z
  simp only [Scan.distance_eq, (hu (e z)).eq_iff, Service.right, one_mul]

theorem read [∀ a, Fintype (G a)] [∀ a, DecidableEq (G a)]
    (hn : Num Γ n) (hu : ∀ a, Function.Injective (u a))
    (hs : PermList Γ (fun a => (s a).map (u a))) (hb : Num Γ b)
    (h : ∀ a, (n a).factorial ≤ b a) :
    PermList Γ (fun a => (listing (s a)).map (u a)) := by
  have hsize (a : α) : (listing (s a)).length ≤ b a := by
    refine (Sift.orbitReps_length (Service.right (G a)) 1 (s a)).trans ?_
    rw [← Nat.card_eq_fintype_card]
    refine (Nat.card_le_card_of_injective _ (hu a)).trans ?_
    rw [Nat.card_perm, Nat.card_fin]
    exact h a
  have he (a : α) :
      Sift.stages (Service.right (G a)) 1 (s a) (b a) = listing (s a) := by
    apply Sift.stages_eq_orbitReps
    exact hsize a
  have hl (a : α) :
      (Sift.stages (Service.right (G a)) 1 (s a) (b a)).length ≤ b a := by
    rw [he]
    exact hsize a
  apply Word.congr (Seed.stages (fun a => Service.right (G a)) (fun _ => 1)
    u s hn hb hs hl (regular u hn hu))
  intro a
  simp only [he]

theorem merge (S : ∀ a, Set (G a)) (hn : Num Γ n)
    (hs : PermList Γ (fun a => (s a).map (u a)))
    (ht : Num (Γ.bindFin fun a => (s a).length)
      (fun z => bit ((s z.1).get z.2 ∈ S z.1))) :
    Word Γ (fun a => Solvable.reply (u a)
      (GeneratorCoset.mergeSuccesses (branches (S a) (s a)))) := by
  classical
  have values := Probe.entries (l := s) (f := fun a => u a) hs hn
  have pass := Probe.singleIf (p := fun z => (s z.1).get z.2 ∈ S z.1) values ht
  have keep := Probe.collect (l := s) (fun a g => if g ∈ S a then [u a g] else [])
    (Probe.count (l := s) (f := fun a => u a) hs) pass
  refine Cyclic.merge_shared u (fun a => branches (S a) (s a)) (fun _ => []) ?_
    hn ?_ (PermList.empty n)
  · intro a z hz
    obtain ⟨g,_,rfl⟩ := List.mem_map.mp hz
    rfl
  · apply Word.congr keep
    intro a
    simp only [branches, selected, List.map_map, Function.comp_def, Probe.filter_eq,
      decide_eq_true_eq]

end GI.RAM.First.Quartic.Inflation.Affine.Letters
