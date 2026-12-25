module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Span.Enlarge

@[expose] public section

/-!
# Computing the complementary cyclic space in the stated order
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.Span

open Formula Image GI.Position.Equalizer GI.RAM.Quartic
open GI.Faithful GI.Position.Batches.Mixed GI.Primitive Module
open GI.FiniteAlgebra (Coordinates)


open GI.RAM.First.Quartic.Inflation.Affine.Mixed.Prime
open GI.Position.Batches GI.RAM.Quartic.Elimination

open GI.RAM.First.Quartic.Inflation.Affine.Mixed.Cover

variable {α β : Type} {Γ : Formula.Context α} {Δ : Formula.Context β} {x : α → Prime.Job}

variable (h : Prime.Visible Γ x) (gs : ∀ i, List (x i).N.A.ambient)
    (hg : PermList Γ (fun i => (gs i).map (x i).amb))

include h hg


theorem orbit (v : ∀ i, (x i).N.V) (hv : Word Γ (fun i => (x i).row (v i))) :
    Word Γ (fun i => (x i).rows ((x i).N.D.spanRows (x i).b (gs i) (v i))) := by
  let l := fun i k => (x i).N.D.iterated (x i).b (gs i) (v i) k
  let w := fun i k => (x i).rows (l i k)
  let Δ := (Γ.reindex (@Prod.fst α ℕ)).adjoin (fun z => w z.1 z.2)
  have first : Word Γ (fun i => w i 0) :=
    Elimination.singleton (cs := fun i => (x i).r.tests) (x := v) hv
  have step : Word Δ (fun z => w z.1 (z.2+1)) := by
    have hd : Prime.Visible Δ (fun z => x z.1) :=
      h.pull Prod.fst some (fun _ _ => rfl)
    have rows := enlarge hd (fun z => gs z.1)
      (Word.pull hg Prod.fst some (fun _ _ => rfl))
      (fun z => l z.1 z.2) (Word.input Δ none)
    exact echelon hd.seen rows
  have n := h.seen.n.add (Num.const Γ 1)
  exact Word.iterate (v := w) first n step
    (capacity_num h.seen.prime n (RestoreRAM.width h.seen)) (fun i k _ => size _ _ _ k)

omit hg in
theorem cyclic (I : ∀ i, Finset (x i).N.X) (u : Shown Γ (fun i => board (x i).a) I)
    (v : ∀ i, (x i).N.V) (hv : Word Γ (fun i => (x i).row (v i))) :
    Word Γ (fun i => (x i).rows ((x i).N.R.cyclic (I i) (x i).N.D (x i).b (v i))) :=
  orbit h _ (h.independent I u) v hv

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.Span

