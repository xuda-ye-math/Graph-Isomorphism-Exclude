module

public import GIReduce.Table.Fixed.Merge.Order
public import GIMachine.First.Scan.Iterate

@[expose] public section

/-!
# Reproducing the ordered list of lifts with a supplied reserve

The table algorithm caps the image search at its exact order. The
register machine can use the public reserve instead. Once the smaller
search succeeds, a larger cap and more fuel give the same literal
list, including the chosen representative of each image element.
-/

namespace GI.RAM.First.Quartic.TerminalLifts

open GI.Tables GI.Faithful Formula

section
variable {G X : Type} [Group G] [DecidableEq X] (ρ : RightAction G X)
    (x : X) (s : List G)

theorem search_mono {m n f k : ℕ} {u l : List G} (hm : m ≤ n) (hf : f ≤ k)
    (h : Bounded.search ρ x s m f u = some l) :
    Bounded.search ρ x s n k u = some l := by
  induction f generalizing k u with
  | zero => contradiction
  | succ f ih =>
    cases k with
    | zero => omega
    | succ k =>
      simp only [Bounded.search] at h ⊢
      split at h
      · rename_i done
        rw [ite_eq_left done]
        exact h
      · rename_i more
        rw [ite_eq_right more]
        split at h
        · rename_i fits
          rw [ite_eq_left (fits.trans hm)]
          exact ih (Nat.le_of_succ_le_succ hf) h
        · contradiction

end

theorem cap_eq {G : Type} [Group G] {q : ℕ} (ρ : RightAction G (Fin q))
    (s : List G) (hs : listGroup s = ⊤) {W : ℕ} (hw : (Tables.Image.all ρ s hs).length ≤ W) :
    Tables.Image.list ρ s W = some (Tables.Image.all ρ s hs) := by
  rw [Tables.Image.all_length,← Tables.Image.order_exact ρ s hs] at hw
  exact search_mono (Tables.Image.action ρ) 1 s hw hw
    (Option.some_get (Tables.Image.list_complete ρ s hs)).symm

theorem all_word {α : Type} {Γ : Context α} {p q W : α → ℕ}
    {G : α → Type} [∀ i, Group (G i)] (ρ : ∀ i, RightAction (G i) (Fin (q i)))
    (v : ∀ i, G i →* Perm (p i)) (s : ∀ i, List (G i)) (hs : ∀ i, listGroup (s i) = ⊤)
    (bound : ∀ i, (Tables.Image.all (ρ i) (s i) (hs i)).length ≤ W i)
    (hp : Num Γ p) (hq : Num Γ q) (hw : Num Γ W)
    (h : Scan.Batch Γ (fun i => (s i).map ((v i).prod (ρ i).toPerm))) :
    Scan.Batch Γ (fun i =>
      (Tables.Image.all (ρ i) (s i) (hs i)).map ((v i).prod (ρ i).toPerm)) := by
  refine Word.congr (Scan.optional_result hp hq hw h).batch (fun i => ?_)
  dsimp only
  rw [Scan.state_eq,cap_eq (ρ i) (s i) (hs i) (bound i)]
  rfl

end GI.RAM.First.Quartic.TerminalLifts
