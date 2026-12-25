module

public import GIMachine.Quartic.Binary.Bezout
public import GIMachine.Quartic.Solvable.Multiplicative.Arithmetic

@[expose] public section

/-!
# The scalar-lift Bézout step on permutation tables

The factored inputs can be much larger than the permutation degree.
Convert the two lists to binary products and run the Euclidean action
with permutation inversion. A zero product and an empty list are both
covered by the same formula.
-/

namespace GI.RAM.First.Quartic.Inflation.Solvable.Multiplicative

open Formula Atom GI.RAM.Quartic

variable {α : Type} {Γ : Context α}

theorem product_binary {l : α → List ℕ} (hl : Word Γ (fun a => Codec.nat.list.put (l a))) :
    Word Γ (fun a => Binary.code (l a).prod) := by
  apply (Binary.prod (fun a => (l a).get) (Restrict.count_num hl) (values hl)).congr
  intro a
  rw [← Fin.prod_ofFn,List.ofFn_get]

theorem source_inv (v : α → View) (hn : Num Γ (fun a => (v a).n)) :
    Inversion Γ (fun a => (v a).G) (fun a => source (v a)) := by
  intro β Δ e inc x hx
  apply Word.congr (Scan.Table.inv (p := fun b => (v (e b)).act (x b)) hx (hn.weaken inc))
  intro b
  exact congrArg (Codec.permutation (v (e b)).n).put (map_inv (v (e b)).act (x b)).symm

theorem combine_word (v : α → View) (x y : ∀ a, (v a).G) (m n : α → List ℕ)
    (hn : Num Γ (fun a => (v a).n))
    (hx : Scan.Table Γ (fun a => (v a).act (x a)))
    (hy : Scan.Table Γ (fun a => (v a).act (y a)))
    (hm : Word Γ (fun a => Codec.nat.list.put (m a)))
    (hn' : Word Γ (fun a => Codec.nat.list.put (n a)))
    (hc : ∀ a, Commute (x a) (y a)) :
    Scan.Table Γ (fun a => (v a).act (x a ^ Nat.gcdA (m a).prod (n a).prod *
      y a ^ Nat.gcdB (m a).prod (n a).prod)) :=
  ((source_data v hn).combineBinary (source_inv v hn) x y hx hy
    (product_binary hm) (product_binary hn') hc).2

end GI.RAM.First.Quartic.Inflation.Solvable.Multiplicative
