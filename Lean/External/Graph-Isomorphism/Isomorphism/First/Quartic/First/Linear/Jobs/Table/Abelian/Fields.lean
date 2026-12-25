module

public import Isomorphism.First.Quartic.First.Linear.Jobs.Table.Abelian.Mark
public import GIMachine.First.Affine.Single.Collect

@[expose] public section

/-!
# Reading a field across a list of marked columns

An offset is the total width of preceding columns in the relevant
coordinate. The last point is the distinguished singleton. Its
value is the sum of all widths. The empty list therefore works with
the same scan.
-/

noncomputable section

namespace GI.Quartic.TableRAM.Primitive.Abelian

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.ShortRead
open GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.Faithful GI.Tables GI.Tables.Fixed GI.Tables.Fixed.Radical
open Labelled.Subsets (Place Permit RunsAt)

namespace Fields

open GI.RAM.First.Affine.Single
open GI.Tables.Label

variable {α : Type} {Γ : Context α} {G : α → Type} [∀ i, Group (G i)]

theorem piece_word (M : ∀ i, Marking (G i)) (f : ∀ i, Fin (M i).n → ℕ)
    (hn : Num Γ (fun i => (M i).n)) {b : α → ℕ} (hb : Num Γ b)
    (hf : Num (Γ.bindFin fun i => (M i).n) (fun z => f z.1 z.2)) :
    Word Γ (fun i => fields (List.ofFn fun j => b i + f i j)) := by
  let m := fun i => (M i).n
  apply (Word.tabulateFin hn (f := fun i j => Codec.nat.put (b i + f i j))
    (((hb.liftFin m).add hf).put)).congr
  intro i
  rw [fields,List.flatMap_def,List.map_ofFn]
  rfl

variable (l : ∀ i, List (Marking (G i)))
    (d : ∀ i, Marking (G i) → ℕ) (f : ∀ i, (M : Marking (G i)) → Fin M.n → ℕ)
    (spec : ∀ i, Field (d i) (f i))
    (hm : Num Γ (fun i => (l i).length))
    (hn : Num (Γ.bindFin fun i => (l i).length) (fun z => ((l z.1).get z.2).n))
    (hd : Num (Γ.bindFin fun i => (l i).length) (fun z => d z.1 ((l z.1).get z.2)))
    (hf : Num ((Γ.bindFin fun i => (l i).length).bindFin
      fun z => ((l z.1).get z.2).n) (fun t => f t.1.1 ((l t.1.1).get t.1.2) t.2))

include spec hm hn hd hf

theorem word : Word Γ (fun i => piece (f i) (Affine.Single.combine (l i)) 0) := by
  let m := fun i => (l i).length
  let M := fun z : Σ i, Fin (m i) => (l z.1).get z.2
  have block := piece_word M (fun z => f z.1 (M z)) hn (offset_num d l hm hd) hf
  have start := Word.tabulateFin hm
    (f := fun i j => piece (f i) ((l i).get j) (offset (d i) (l i) j)) block
  apply (start.append (total_num d l hm hd).put).congr
  intro i
  simp only [Affine.Single.collect (d i) (f i) (spec i),Nat.zero_add]

theorem read : Num (Γ.bindFin fun i => (Affine.Single.combine (l i)).n)
    (fun z => f z.1 (Affine.Single.combine (l z.1)) z.2) := by
  let n := fun i => (Affine.Single.combine (l i)).n
  have w := word l d f spec hm hn hd hf
  exact ((w.liftFin n).field (Num.finIndex Γ n)).congr
    (fun z => read_piece (f z.1) (Affine.Single.combine (l z.1)) z.2)

end Fields

end GI.Quartic.TableRAM.Primitive.Abelian

