module

public import Isomorphism.LogSquared.CoordinateRAM.PointPrefixBook

@[expose] public section

/-! # Compile the depth recursion from uniform reads of a single layer -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.RAM.ShortRead GI.LogSquared.Positions GI.LogSquared.Positions.Mixed
open GI.Position.Batches GI.Position.Batches.Coupling
open GI.RAM.First.Quartic.Inflation.Affine.Mixed.Local

namespace PrefixRead

variable {G K I : α → Type} [∀ i, Group (G i)] [∀ i, Group (K i)]
    {n : α → ℕ} {U : ∀ i, (G i × K i) →* Perm (n i)}
    {F : ∀ i, ∀ p : Pair (G i × K i), p.Reply}
    {A : ∀ i, Named (G i) (I i)}
    [∀ i, DecidableEq (A i).Frame] [∀ i, DecidableEq (G i)]
    (D : ∀ i, Prefix.Data (A i) (K i)) (N : α → ℕ)
open GI.RAM.First.Quartic.Inflation.Affine.Mixed

abbrev Table (Γ : Formula.Context α) (U : ∀ i, (G i × K i) →* Perm (n i))
    (c : ∀ i, Prefix.Cache (A i) (K i)) :=
  Archive.Visible Γ (fun i (p : (A i).Frame × G i) => Solvable.reply (U i) (c i p.1 p.2))
    (fun i => slots (A i) (D i) (N i))

theorem build (h : Service Γ U F) (hn : Num Γ N)
    (first : Archive.Visible Γ (fun i => initial (A i) (D i) (U i))
      (fun i => slots (A i) (D i) (N i)))
    (run : ∀ {β : Type} {Δ : Formula.Context β} {e : β → α}, Inclusion Γ Δ e →
      ∀ d : β → ℕ, Num Δ d → (∀ i, d i ≤ N (e i)) →
      Table (fun i => D (e i)) (N ∘ e) Δ (fun i => U (e i))
        (fun i => previous (A (e i)) (D (e i)) (N (e i)) (F (e i)) (d i)) →
      Table (fun i => D (e i)) (N ∘ e) Δ (fun i => U (e i))
        (fun i => saved (A (e i)) (D (e i)) (N (e i)) (F (e i)) (d i))) :
    Table D N Γ U (fun i => saved (A i) (D i) (N i) (F i) (N i)) := by
  let l := fun i => slots (A i) (D i) (N i)
  have z : Table D N Γ U (fun _ _ _ => none) := Archive.visible first.count (Word.bit _ false)
  have start := run (e := id) (Δ := Γ) ⟨id,fun _ _ => rfl⟩ (fun _ => 0)
    (Num.const _ 0) (fun _ => Nat.zero_le _) z
  refine books l (fun i => entry (A i) (D i) (N i) (F i) (U i))
    (fun i => allowance (A i) (D i) (U i)) N hn start ?_ ?_ ?_
  · exact Archive.visible first.count
      (first.entries.append (((reply_width h.width).liftFin (fun i => (l i).length)).put))
  · exact fun i d p hp => entry_le (A i) (D i) (N i) (F i) (U i) (h.faithful i) d p hp
  · intro β Δ e inc j idx old
    exact run inc (fun i => (j i).val+1) (idx.add (Num.const _ 1)) (fun i => (j i).isLt) old

end PrefixRead

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
