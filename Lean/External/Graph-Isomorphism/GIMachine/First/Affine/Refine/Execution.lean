module

public import GIMachine.First.Affine.Refine.Result
public import GIMachine.First.Affine.Refine.Step

@[expose] public section

/-!
# Iterating a bounded splitter and collecting the leaf lists

The splitter reads an interval and an index. Iteration keeps only a
single path, whose packet has a uniform size bound in the degree.
All indices are visited in increasing order up to the split threshold.
-/

namespace GI.RAM.First.Affine.Refine

open Formula GI.Tables.Fixed

variable {α : Type} {Γ : Context α} {d k : α → ℕ} {x : ∀ a, ImageTask (d a) (k a)}
    (D : ∀ a, Splitter (d a) (k a))

def CanStep (x : ∀ a, ImageTask (d a) (k a)) : Prop :=
  ∀ {β : Type} {Δ : Context β} (e : β → α) (S : ∀ z, Span (x (e z))) (i : β → ℕ),
    Image.Data Δ (fun z => x (e z)) → Word Δ (fun z => (S z).wire) → Num Δ i →
    Word Δ (fun z => ((S z).step (D (e z)) (i z)).wire)

theorem path_word (S : ∀ a, Span (x a)) {i : α → ℕ}
    (run : CanStep D x) (h : Image.Data Γ x)
    (hw : Word Γ (fun a => (S a).wire)) (hi : Num Γ i) :
    Word Γ (fun a => ((S a).path (D a) (i a) ((x a).b*(x a).b+1)).wire) := by
  let T := fun a j => (S a).path (D a) (i a) j
  let w := fun a j => (T a j).wire
  let Δ := (Γ.reindex (@Prod.fst α ℕ)).adjoin (fun z => w z.1 z.2)
  have hd : Image.Data Δ (fun z => x z.1) :=
    ⟨h.size.pull Prod.fst some (fun _ _ => rfl), h.bound.pull Prod.fst some (fun _ _ => rfl),
      Word.pull h.ambient Prod.fst some (fun _ _ => rfl)⟩
  have body := run Prod.fst (fun z => T z.1 z.2) (fun z => i z.1) hd
    (Word.input Δ none) (hi.pull Prod.fst some (fun _ _ => rfl))
  have q := capacity_num h
  refine Word.iterate (v := w) hw ((h.size.mul h.size).add (Num.const _ 1))
    (body.congr ?_) (q.add q) (fun _ _ _ => Span.space _)
  intro z
  simp only [w,T,Span.path,Function.iterate_succ_apply']

theorem run_series (S : ∀ a, Span (x a)) (run : CanStep D x)
    (h : Image.Data Γ x) (hw : Word Γ (fun a => (S a).wire)) :
    Word Γ (fun a => series ((D a).refineBelow (x a) (S a).bot (S a).top (S a).lt).1) := by
  let n := fun a => SplitWork.threshold (x a)
  let e := @Sigma.fst α (fun a => Fin (n a))
  let Y := fun z => S (e z)
  let E := fun z => D (e z)
  have step : CanStep E (fun z => x (e z)) :=
    fun f => run (e ∘ f)
  have paths := path_word E Y step (h.liftFin n) (hw.liftFin n) (Num.finIndex Γ n)
  obtain ⟨hc,hv⟩ := leaf_word E Y (h.liftFin n) paths (Num.finIndex Γ n)
  exact series_word (fun a => ((D a).refineBelow (x a) (S a).bot (S a).top (S a).lt).1)
    h.bound (fun a => (S a).cap) hc hv

end GI.RAM.First.Affine.Refine
