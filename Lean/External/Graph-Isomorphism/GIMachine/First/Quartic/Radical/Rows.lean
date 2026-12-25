module

public import GIMachine.First.Quartic.Radical.Transport
public import GIMachine.First.Direct.Extension.Columns
public import GIMachine.First.Restrict.Select

@[expose] public section

/-!
# Initial side names and rectangular input

The single square grid in a transitive call is retained byte for byte.
Both side lists use the selected transporters in the same row order.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Transitive

open GI.Tables GI.Faithful Formula Image

def square {H : Type} [Group H] {d p k : ℕ} (R : Numbered d p H)
    (τ : RightAction H (Fin k)) (c : Cells H k) : Tables.Packet :=
  ⟨p,k,R.gens.map (R.action.prod τ.toPerm),
    fun i j => (c i j).map (GeneratorCoset.project R.action)⟩

variable {α : Type} {Γ : Context α} {d p k n : α → ℕ}
    {G H : α → Type} [∀ i, Group (G i)] [∀ i, Group (H i)]
    {W : ∀ i, Numbered (d i) (p i) (G i)}

theorem generators (R : ∀ i, Numbered (d i) (p i) (H i))
    (τ : ∀ i, RightAction (H i) (Fin (k i)))
    (hp : Num Γ p) (hk : Num Γ k)
    (hc : Scan.Batch Γ (fun i => (R i).gens.map ((R i).action.prod (τ i).toPerm))) :
    PermList Γ (fun i => (R i).gens.map (R i).action) := by
  apply Word.congr (Direct.Extension.left hp hk hc)
  intro i
  dsimp only
  rw [List.map_map]
  rfl

variable (S : ∀ i, Fixed.Scope (W i) (H i))
    (τ : ∀ i, RightAction (H i) (Fin (k i))) (a : ∀ i, Fin (k i))
    (c : ∀ i, Cells (H i) (k i))
    (ht : ∀ i j, ∃ g, (τ i).act (a i) g = j)
    (ha : Num Γ (fun i => (a i).val))
    (h : Word Γ (fun i => (square (S i).base (τ i) (c i)).encode))

include ht ha h

theorem rect : Word Γ (fun i => Restriction.rect (S i).base
    (Label.Orbit.rows (S i) (τ i) (a i)) (Label.Orbit.rows (S i) (τ i) (a i)) (c i)) := by
  have hs := side (fun i => (S i).base) τ a ht
    (Restrict.degree_num h) (Restrict.rows_num h) ha (Restrict.columns_word h)
  have hm := (Restrict.matrix_word h).congr
    (fun i => (Restriction.matrix_rows (S i) (τ i) (a i) (c i)).symm)
  exact First.Labels.writePair hs (First.Labels.writePair hs hm)

theorem names (ρ : ∀ i, RightAction (H i) (Fin (n i)))
    (hb : ∀ i, (ρ i).toPerm.ker ≤ (τ i).toPerm.ker) :
    Word Γ (fun i => Restriction.names (S i).base
      (Label.Orbit.problem (S i) (τ i) (a i) (hb i))) := by
  have hp : Num Γ p := Restrict.degree_num h
  have hk : Num Γ k := Restrict.rows_num h
  have hc := Restrict.columns_word h
  exact First.Labels.writePair (actors (fun i => (S i).base) τ a ht hp hk ha hc)
    (generators (fun i => (S i).base) τ hp hk hc)

end GI.RAM.First.Quartic.Transitive
