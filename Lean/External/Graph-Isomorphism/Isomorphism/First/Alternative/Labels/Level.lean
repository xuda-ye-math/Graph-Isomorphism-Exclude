module

public import Isomorphism.First.Alternative.Labels.Join
public import Isomorphism.First.Alternative.Labels.Fold

@[expose] public section

/-!
# A whole refinement level

Each row scans all possible partners in increasing order. A second
scan over the first point gives the exact list-product order. Both
scans retain just the current relation and a bounded position.
-/

noncomputable section

namespace GI.RAM.FrameTable.Labels

open Formula GI.Service

def scanRow {d : ℕ} (x : Faithful.Input d) (P Q : Partition x.domain)
    (i : Fin x.degree) :=
  (List.finRange x.degree).foldl
    (fun R j => P.joinPair x.cover.generators x.cover.generated R (i,j)) Q

theorem scan_eq {d : ℕ} (x : Faithful.Input d) (P : Partition x.domain) :
    (List.finRange x.degree).foldl (scanRow x P) (Partition.discrete x.domain) =
      P.nextLevel x.cover.generators x.cover.generated := by
  rw [Partition.nextLevel,product_fold]
  rfl

variable {α : Type} {Γ : Context α} {d : α → ℕ} {x : ∀ a, Faithful.Input (d a)}
    {P Q : ∀ a, Partition (x a).domain} {i : ∀ a, Fin (x a).degree}

theorem row_grid (h : Source Γ x) (hs : ∀ a, 0 < (x a).degree)
    (hp : Grid Γ (fun a => (P a).r.r)) (hq : Grid Γ (fun a => (Q a).r.r))
    (hi : Num Γ (fun a => (i a).val)) :
    Grid Γ (fun a => (scanRow (x a) (P a) (Q a) (i a)).r.r) := by
  have cap := h.degree.mul (h.degree.mul (Num.const _ 2))
  refine foldFin (Y := fun a => Partition (x a).domain) h.degree hs
    (fun _ R => table R.r.r)
    (fun a R j => (P a).joinPair (x a).cover.generators (x a).cover.generated R (i a,j))
    Q cap (fun _ _ => table_length _) hq.word ?_
  intro β Δ e inc R j hr hj
  exact (join_grid (h.weaken inc) (P := fun z => P (e z)) (Q := R)
    (i := fun z => i (e z)) (j := j) (hp.weaken inc) hr (hi.weaken inc) hj).word

theorem next_grid (h : Source Γ x) (hs : ∀ a, 0 < (x a).degree)
    (hp : Grid Γ (fun a => (P a).r.r)) :
    Grid Γ (fun a => ((P a).nextLevel (x a).cover.generators (x a).cover.generated).r.r) := by
  have cap := h.degree.mul (h.degree.mul (Num.const _ 2))
  have loop := foldFin (Y := fun a => Partition (x a).domain) h.degree hs
    (fun _ R => table R.r.r) (fun a => scanRow (x a) (P a))
    (fun a => Partition.discrete (x a).domain) cap (fun _ _ => table_length _)
    (discrete_grid h).word (by
      intro β Δ e inc R i hr hi
      exact (row_grid (h.weaken inc) (P := fun z => P (e z)) (Q := R) (i := i)
        (fun z => hs (e z)) (hp.weaken inc) hr hi).word)
  apply loop.congr
  intro a
  rw [scan_eq]

theorem terminal_grid (h : Source Γ x) (hs : ∀ a, 0 < (x a).degree) :
    Grid Γ (fun a => ((x a).domain.terminal (x a).cover.generators (x a).cover.generated).r.r) := by
  let forest := fun a => (x a).domain.forest (x a).cover.generators (x a).cover.generated
  let v := fun a k => table (forest a k).r.r
  let Δ := (Γ.reindex (@Prod.fst α ℕ)).adjoin (fun z => v z.1 z.2)
  have inc : Inclusion Γ Δ Prod.fst := ⟨some,fun _ _ => rfl⟩
  have state : Grid Δ (fun z => (forest z.1 z.2).r.r) := Word.input Δ none
  have step := next_grid (h.weaken inc) (P := fun z : α × ℕ => forest z.1 z.2)
    (fun z => hs z.1) state
  have done := Word.iterate (v := v) (initial_grid h).word (First.Cap.log_num h.degree)
    step.word (h.degree.mul (h.degree.mul (Num.const _ 2))) (fun _ _ _ => table_length _)
  apply done.congr
  intro a
  change _ = v a (Nat.clog 2 (Fintype.card (Fin (x a).degree)))
  rw [Fintype.card_fin]

end GI.RAM.FrameTable.Labels
