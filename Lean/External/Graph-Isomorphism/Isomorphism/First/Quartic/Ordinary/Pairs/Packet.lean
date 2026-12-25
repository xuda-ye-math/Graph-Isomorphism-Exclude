module

public import Isomorphism.First.Quartic.First.Linear.Engine.Payload
public import Isomorphism.First.Alternative.Short.Read.Write
public import Isomorphism.First.Alternative.Short.Pullback.Coset

@[expose] public section

/-!
# Building the single-block question from the ordinary payload

Every original letter becomes a local permutation on the unique
block. The outer actions are identities. Both coset lists retain
their input order and the cyclic list is empty.
-/

namespace GI.Quartic.Large.Linear.Engine

variable {phase : Phase}

open GI.RAM GI.RAM.Formula GI.RAM.First GI.Faithful GI.Tables
open GI.Faithful.Packet (row rowCodec rowsCodec)

variable {α : Type} {Γ : Context α} {x : α → Sample}

namespace Pairs

variable {n : α → ℕ} {A : ∀ i, Subgroup (Perm (n i))}

theorem embed (g : ∀ i, A i) (h : Scan.Table Γ (fun i => (A i).subtype (g i))) :
    ShortRead.Row Γ (fun i => row (Pair.embed (A i) (g i))) :=
  ⟨Scan.Table.identity (Num.const Γ 1),h.liftFin (fun _ => 1)⟩

theorem rows_word (a : ∀ i, GeneratorCoset (A i)) (hn : Num Γ n)
    (ha : Word Γ (fun i => ShortRead.Pullback.coset (A i).subtype (a i))) :
    Word Γ (fun i => (rowsCodec (n i) 1).put (Faithful.Packet.rows ((a i).project (Pair.embed (A i))))) := by
  obtain ⟨gens,rep⟩ := ShortRead.Pullback.parts (fun i => (A i).subtype) a hn ha
  let l := fun i => (a i).generators
  let k := fun i => (l i).length
  have count := Atom.Probe.count (l := l) (f := fun i => (A i).subtype) gens
  have g := Atom.Probe.entries (l := l) (f := fun i => (A i).subtype) gens hn
  have data := (embed (A := fun z : Σ i, Fin (k i) => A z.1)
    (fun z => (l z.1).get z.2) g).write (Num.const _ 1)
  have body := Restrict.flatMap_word (l := l)
    (f := fun i y => (rowCodec (n i) 1).put (row (Pair.embed (A i) y))) count data
  have value := (embed (A := A) (fun i => (a i).rep) rep).write (Num.const _ 1)
  apply ((count.put.append body).append value).congr
  intro i
  simp only [l,rowsCodec,Codec.pair,Codec.list,Faithful.Packet.rows,GeneratorCoset.project,List.length_map,
    List.flatMap_map]

end Pairs

theorem single_packet (h : Word Γ (fun i => (x i).j.payload.encode)) :
    Word Γ (fun i => (x i).t.packet.encode) := by
  have p := parse (x := x) h
  let A := fun i => (x i).j.cover.group
  have left := Pairs.rows_word (A := A) (fun i => (x i).j.left) p.n p.left
  have right := Pairs.rows_word (A := A) (fun i => (x i).j.right) p.n p.right
  exact p.n.put.append ((Num.const Γ 1).put.append
    ((Word.append p.generators (Word.append p.relations
      (Image.PermList.empty (fun i => (x i).j.degree)))).append (left.append right)))

theorem Given.single (hx : Given Γ x phase) : Word Γ (fun i => (x i).t.packet.encode) :=
  single_packet (x := x) hx.payload

/-- The prescribed traversal only needs the single exponential and
the ordinary payload. The initial probe already supplies a larger
visible reserve, which can be used to cap the exponentiation. -/
theorem Given.ofWork (hd : Num Γ (fun i => (x i).d))
    (hp : Word Γ (fun i => (x i).j.payload.encode))
    (hw : Num Γ (fun i => (Scales.mk (x i).d).W)) : Given Γ x .frame := by
  have h := single_packet (x := x) hp
  have n : Num Γ (fun i => (x i).t.measure) := (Num.const _ 16).add h.length
  exact ⟨hd,hp,hw,hw.mul (Cap.fixed_power n 26)⟩

theorem Given.frame [Sample.HasFrame phase] (hx : Given Γ x phase) : Given Γ x .frame :=
  Given.ofWork hx.degree hx.payload
    ((Cap.capped hx.scale hx.degree).congr fun i => min_eq_right ((x i).budget_ge phase))

end GI.Quartic.Large.Linear.Engine
