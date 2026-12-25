module

public import Isomorphism.LogSquared.CoordinateRAM.PointPrefixWidth

@[expose] public section

/-! # Iterate variable-length records within a single visible allowance -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open GI.RAM.ShortRead

namespace PrefixRead

variable {X : α → Type} (l : ∀ i, List (X i))
    (v : ∀ i, ℕ → X i → Bits) (b : ∀ i, X i → Bits) (N : α → ℕ)

def book {Y : Type} (s : List Y) (u : Y → Bits) :=
  Replay.receipts ((s.map u).map id)

theorem book_le {Y : Type} (s : List Y) (u t : Y → Bits)
    (h : ∀ y ∈ s, (u y).length ≤ (t y).length) :
    (book s u).length ≤ (book s t).length := by
  simp only [book,Replay.receipts,List.length_append,List.length_map,List.map_id_fun,id_eq]
  apply Nat.add_le_add_left
  induction s with
  | nil => exact le_rfl
  | cons a s ih =>
    simp only [List.map_cons,List.flatMap_cons,List.length_append]
    apply Nat.add_le_add _ (ih (fun y hy => h y (List.mem_cons_of_mem _ hy)))
    simp only [Replay.wrap,List.length_append,Codec.nat_length]
    exact Nat.add_le_add (Nat.add_le_add_right (h a (by simp)) 1) (h a (by simp))

theorem books
    (hn : Num Γ N)
    (init : Archive.Visible Γ (fun i => v i 0) l)
    (cap : Archive.Visible Γ b l)
    (bound : ∀ i d y, y ∈ l i → (v i d y).length ≤ (b i y).length)
    (next : ∀ {β : Type} {Δ : Formula.Context β} {e : β → α}, Inclusion Γ Δ e →
      ∀ j : ∀ i, Fin (N (e i)), Num Δ (fun i => (j i).val) →
      Archive.Visible Δ (fun i => v (e i) (j i).val) (fun i => l (e i)) →
      Archive.Visible Δ (fun i => v (e i) ((j i).val+1)) (fun i => l (e i))) :
    Archive.Visible Γ (fun i => v i (N i)) l := by
  let w := fun i d => book (l i) (v i d)
  let Δ := (Γ.bindFin N).adjoin (fun z => w z.1 z.2.val)
  have inc : Inclusion Γ Δ Sigma.fst := ⟨some ∘ some,fun _ _ => rfl⟩
  have a : Word Γ (fun i => book (l i) (b i)) := cap
  have idx : Num Δ (fun z => z.2.val) :=
    (Num.finIndex Γ N).pull id some (fun _ _ => rfl)
  exact Word.iterateFin (v := w) init hn (next inc Sigma.snd idx (Word.input Δ none))
    a.length (fun i d _ => book_le (l i) (v i d) (b i) (bound i d))

end PrefixRead

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
