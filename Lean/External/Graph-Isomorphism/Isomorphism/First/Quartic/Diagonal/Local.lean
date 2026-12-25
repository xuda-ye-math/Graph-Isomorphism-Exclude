module

public import Isomorphism.First.Quartic.Diagonal.Square

@[expose] public section

/-!
# Local wreath generators and the diagonal coset

All base letters and block swaps are obtained by reading the local
column of a source permutation. No expression for a projected element
as a word in a generating set is required.
-/

namespace GI.RAM.ShortRead.Diagonal

open Formula First GI.Faithful First.Image

def localSource {d : ℕ} (r : Short d) (i : Fin r.q) : List r.Source :=
  r.B.gens.map (fun y => Wreath.singleMap _ _ i (1,y)) ++
    (List.finRange r.q).map (fun j => Wreath.blockMap _ _ (Equiv.swap i j))

theorem single_local {d : ℕ} (r : Short d) (i : Fin r.q) (x : r.B.group) :
    r.second (Wreath.singleMap _ _ i (1,x)) = Wreath.singleMap _ _ i x := by
  refine Wreath.ext ?_ ?_
  rotate_left
  · rfl
  funext j
  change (Pi.mulSingle (M := fun _ => r.J.cover.group × r.B.group) i (1,x) j).2 =
    Pi.mulSingle (M := fun _ => r.B.group) i x j
  by_cases e : j = i
  · rw [e,Pi.mulSingle_eq_same,Pi.mulSingle_eq_same]
  · rw [Pi.mulSingle_eq_of_ne e,Pi.mulSingle_eq_of_ne e]
    rfl

theorem local_projection {d : ℕ} (r : Short d) :
    (List.finRange r.q).flatMap (fun i =>
      (localSource r i).map fun x => r.onLocal (r.second x)) = r.localGens.map r.onLocal := by
  simp only [Short.localGens, Wreath.generators, localSource, List.map_flatMap, List.map_append,
    List.map_map, Function.comp_def, single_local]
  rfl

variable {α : Type} {Γ : Context α} {d : α → ℕ} {r : ∀ a, Short (d a)}

theorem source_row {d : ℕ} (r : Short d) (i : Fin r.q) :
    r.B.gens.map (fun y => r.onSource (Wreath.singleMap _ _ i (1,y))) ++
      (List.finRange r.q).map (fun j => r.onSource (Wreath.blockMap _ _ (Equiv.swap i j))) =
      (localSource r i).map r.onSource := by
  rw [localSource,List.map_append,List.map_map,List.map_map]
  rfl

theorem local_row (h : Shape Γ r) (i : ∀ a, Fin (r a).q)
    (hi : Num Γ (fun a => (i a).val))
    (hg : PermList Γ (fun a => (r a).B.gens.map (r a).B.group.subtype)) :
    PermList Γ (fun a => (localSource (r a) (i a)).map fun g => (r a).onLocal ((r a).second g)) := by
  have x := h.rightLetters (i := i) (l := fun a => (r a).B.gens) hi hg
  have y := h.swaps (i := i) hi
  have w : PermList Γ (fun a => (localSource (r a) (i a)).map (r a).onSource) :=
    Word.congr (x.append y) fun a => congrArg (Codec.permutation _).list.put (source_row (r a) (i a))
  exact h.second_list (fun a => localSource (r a) (i a)) (fun _ => id) w

theorem local_list (h : Shape Γ r) (l : Packet Γ (fun a => (r a).localPacket)) :
    PermList Γ (fun a => (r a).localGens.map (r a).onLocal) := by
  let q := fun a => (r a).q
  have col := local_row (α := Σ a, Fin (q a)) (r := fun z => r z.1)
    (h.liftFin q) Sigma.snd (Num.finIndex Γ q) (l.gens.liftFin q)
  have all := Atom.Strong.collectFin (m := q) (n := fun a => (r a).localDegree)
    (fun a i => (localSource (r a) i).map fun g => (r a).onLocal ((r a).second g))
    h.blocks col
  exact Word.congr all fun a => congrArg (Codec.permutation _).list.put (local_projection (r a))

theorem local_diagonal (h : Shape Γ r)
    (l : PermList Γ (fun a => (r a).localGens.map (r a).onLocal)) :
    Word Γ (fun a => Pullback.coset (r a).square.action
      (Paired.diagonalCoset (r a).localGens)) := by
  have g := synchronized (fun a => (r a).onLocal) h.localDegree (fun a => (r a).localGens)
    (fun _ => id) (fun _ => id) l l
  have e := Scan.Table.identity (h.localDegree.add h.localDegree)
  apply (Word.append g e).congr
  intro a
  simp only [Pullback.coset, Payload.cosetCodec, Codec.pair, Codec.via,
    GeneratorCoset.project,Paired.diagonalCoset,List.map_map,Function.comp_def,map_one]
  rfl

end GI.RAM.ShortRead.Diagonal
