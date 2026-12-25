module

public import Isomorphism.First.Quartic.First.Linear.Jobs.Table.Hierarchy
public import Isomorphism.First.Caller.Layer.Chosen
public import Isomorphism.First.Caller.Parent.Select
public import GIMachine.First.Align.Service

@[expose] public section

/-!
# Computing the deterministic parent labels

The selector reads only the row-action columns, in their given order.
The resulting labels are appended to the original packet before
computing the induced permutation of each parent under each generator.
-/

noncomputable section

namespace GI.Quartic.TableRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.Tables
open GI.Graph.FirstPlans.Frame.Layers (rowInput legend parentData header rows_eq parent_header)

variable {α : Type} {Γ : Context α}

theorem labelWord {n : α → ℕ} {G : α → Type} [∀ i, Group (G i)]
    (ρ : ∀ i, RightAction (G i) (Fin (n i))) (gs : ∀ i, List (G i))
    (hg : ∀ i, listGroup (gs i) = ⊤) (hn : ∀ i, 2 ≤ n i)
    (input : Word Γ (fun i => rowInput (ρ i) (gs i))) :
    Word Γ (fun i => legend (Tables.Least.layer (ρ i) (gs i) (hg i) (hn i))) := by
  let L := First.Least.choice
  let cost := fun k t => L.A k * (16+t)^L.b
  have poly (k : ℕ) : Poly (cost k) :=
    (Poly.const (L.A k)).mul (Align.poly_pow ((Poly.const 16).add Poly.input) L.b)
  apply Align.service L.program cost poly _ input
  intro k i t ht u lo hi
  apply (L.run k (ρ i) (gs i) (hg i) (hn i) u lo hi).mono
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_left
  simp only [rowInput,Codec.list,List.length_append,Codec.nat_length,List.length_map] at ht
  omega

namespace Session.Board

variable {x : α → Session} {b : ∀ i, (x i).Board}
    (h : ∀ i, 2 ≤ (b i).n) (word : Word Γ (fun i => (b i).word))

include word h

theorem labels : Word Γ (fun i => legend ((b i).parent (h i))) := by
  have hs := Parent.rows_word (t := fun i => (b i).table) word
  exact labelWord (fun i => (b i).action) (fun i => (x i).R.gens)
    (fun i => (x i).R.generated) h
    (hs.congr fun i => rows_eq (x i).R (b i).action (b i).cell)

theorem count : Num Γ (fun i => (b i).arity (h i)) :=
  (labels h word).headField.congr (fun _ => field_zero _ _)

theorem induced : Word Γ (fun i => header (x i).R ((b i).upper (h i))) := by
  let p := fun i => parentData (x i).R ((b i).parent (h i)) (b i).cell
  have wire : Word Γ (fun i => (p i).wire) := (labels h word).append word
  exact (Parent.Data.upper_word wire).congr
    (fun i => parent_header (x i).R ((b i).parent (h i)) (b i).cell)

end Session.Board
end GI.Quartic.TableRAM

