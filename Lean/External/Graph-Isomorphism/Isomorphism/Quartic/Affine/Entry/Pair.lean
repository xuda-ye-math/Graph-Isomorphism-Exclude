module

public import Isomorphism.First.Quartic.Ordinary.Listed.Coset
public import Isomorphism.First.Alternative.Short.Read.Write
public import GIReduce.Bound.Layers.Encoding

@[expose] public section

/-!
# Serializing the paired source retained by an affine entry

Both coordinates have one wreath block. Restore its trivial outer
action and write the local permutation. Preserve the order of the
paired generators and write the representative last.
-/

namespace GI.Quartic.Large.Linear.Engine.Pairs

open GI.RAM GI.RAM.Formula GI.RAM.First GI.Faithful

variable {α : Type} {Γ : Context α} (x : α → Sample)

theorem singleRow (g : ∀ i, (x i).t.Source)
    (hg : Scan.Table Γ (fun i => (x i).base (g i))) :
    ShortRead.Row Γ (fun i => Packet.row (g i)) := by
  refine ⟨Word.congr (Scan.Table.identity (Num.const Γ 1)) ?_,
    Word.congr (hg.liftFin (fun _ => 1)) ?_⟩
  · intro i
    exact congrArg (Codec.permutation 1).put (Subsingleton.elim _ _)
  · intro z
    have e : (0 : Fin 1) = z.2 := Subsingleton.elim _ _
    exact congrArg (fun k : Fin 1 => (Codec.permutation (x z.1).j.degree).put
      ((x z.1).j.cover.group.subtype ((g z.1).base k))) e

theorem twinWord (g : ∀ i, Item (x i)) (hn : Num Γ (fun i => (x i).j.degree))
    (hg : Word Γ (fun i => pair (x i) (g i))) :
    Word Γ (fun i => (x i).t.twinCodec.put ((x i).t.twin (g i))) := by
  obtain ⟨l,r⟩ := split x g hn hg
  exact ((singleRow x (fun i => (g i).1) l).write (Num.const Γ 1)).append
    ((singleRow x (fun i => (g i).2) r).write (Num.const Γ 1))

theorem pairBits (p : ∀ i, GeneratorCoset (Item (x i)))
    (hn : Num Γ (fun i => (x i).j.degree))
    (hp : Word Γ (fun i => ShortRead.Pullback.coset (action (x i)) (p i))) :
    Word Γ (fun i => (x i).t.pairBits (p i)) := by
  obtain ⟨len,entries,rep⟩ := read x p hn ((coset x p hn).mpr hp)
  let l := fun i => (p i).generators
  let n := fun i => (l i).length
  have hw := twinWord (fun z : Σ i, Fin (n i) => x z.1)
    (fun z => (l z.1).get z.2) (hn.liftFin n) entries
  have seq := Restrict.flatMap_word (l := l)
    (f := fun i y => (x i).t.twinCodec.put ((x i).t.twin y)) len hw
  apply ((len.put.append seq).append (twinWord x (fun i => (p i).rep) hn rep)).congr
  intro i
  simp only [l,TopQuestion.pairBits,TopQuestion.pairData,TopQuestion.pairCodec,Codec.pair,
    Codec.list,List.length_map,List.flatMap_map]

end GI.Quartic.Large.Linear.Engine.Pairs
