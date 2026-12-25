module

public import GIMachine.First.Affine.Refine.Shape
public import GIMachine.First.Affine.Refine.Execution
public import GIMachine.First.Affine.Refine.Cosets
public import GIReduce.Table.Fixed.Estimates.Search.Price

@[expose] public section

/-!
# Exact refinement below the affine radical

The order of the radical fits below the threshold at exponent ten.
Every subinterval admits an exhaustive search after the seed tests.
The series is collected from the lower to the upper endpoint, using
the exact generator order chosen at every intermediate subgroup.
-/

namespace GI.RAM.First.Affine.Refine

open Formula GI.Tables GI.Tables.Fixed

variable {α : Type} {Γ : Context α} {d k : α → ℕ}

theorem candidates_word {x : ∀ a, ImageTask (d a) (k a)} (S : ∀ a, Span (x a))
    (h : Image.Data Γ x) (hw : Word Γ (fun a => (S a).wire)) :
    Image.Visible Γ x (fun a => (S a).candidates) := by
  obtain ⟨hb,hu⟩ := endpoints (S := S) h hw
  have hc := enumeration h hb hu (fun a => (S a).lt) (fun a => (S a).small)
  apply Word.congr ((h.seeds hu).append hc)
  intro a
  simp only [Span.candidates, List.map_append]

theorem search_step (x : ∀ a, ImageTask (d a) (k a)) (I : ∀ a, Search (d a) (k a))
    (t : α → Rates) : CanStep (fun a => (I a).splitter (t a)) x := by
  intro β Δ e S i h hw hi
  exact step_word S (fun z => I (e z)) (fun z => t (e z)) h hw hi (candidates_word S h hw)

theorem below (x : ∀ a, ImageTask (d a) (k a)) (I : ∀ a, Search (d a) (k a))
    (t : α → Rates) (B U : ∀ a, Node (x a))
    (lt : ∀ a, (B a).group < (U a).group)
    (cap : ∀ a, Nat.card (U a).group ≤ SplitWork.threshold (x a))
    (h : Image.Data Γ x) (hb : Image.Given Γ x B) (hu : Image.Given Γ x U) :
    Word Γ (fun a => series
      (((I a).splitter (t a)).refineBelow (x a) (B a) (U a) (lt a)).1) :=
  run_series (fun a => (I a).splitter (t a))
    (fun a => ⟨B a,U a,lt a,cap a⟩) (search_step x I t) h (Word.append hb hu)

theorem ordered (x : ∀ a, ImageTask (d a) 10) (r t : α → Rates) (U : ∀ a, Node (x a))
    (lt : ∀ a, (Node.bot (x a)).group < (U a).group)
    (small : ∀ a, Nat.card (U a).group ≤ (x a).b ^ 14)
    (h : Image.Data Γ x) (hu : Image.Given Γ x U) :
    Word Γ (fun a => series ((((AtomSearch.search (r a) (d a) 10).splitter (t a)).refineBelow
      (x a) (Node.bot (x a)) (U a) (lt a)).1)) :=
  below x (fun a => AtomSearch.search (r a) (d a) 10) t (fun a => Node.bot (x a)) U lt
    (fun a => (small a).trans
      ((Nat.pow_le_pow_left (x a).rows 14).trans (Power.threshold (x a))))
    h (Image.Data.bottom Γ x) hu

end GI.RAM.First.Affine.Refine
