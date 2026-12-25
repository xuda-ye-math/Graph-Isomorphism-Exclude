module

public import Isomorphism.First.Quartic.First.Linear.Jobs.Table.Orbit
public import Isomorphism.First.Caller.Layer.Interface
public import GIMachine.First.Direct.Extension.Columns
public import GIMachine.First.Restrict.Assemble
public import GIReduce.Table.Primitive.Reduction

@[expose] public section

/-!
# A visible state for the bottom-up primitive hierarchy

The semantic state contains an action and a compact matrix. The RAM
sees only the standard numbered table packet. In particular, the first
state must be reconstructed from the original packet and a row index.
-/

noncomputable section

namespace GI.Quartic.TableRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image
open GI.Faithful GI.Tables
open GI.Graph.FirstPlans.Frame.Layers (packet)

namespace Session

variable (x : Session)

structure Board where
  n : ℕ
  action : RightAction x.G (Fin n)
  cell : Cells x.G n
  positive : 1 ≤ n
  bounded : n ≤ x.t.rows
  transitive : action.Transitive
  compatible : Compatible action (entries cell)
  small : SmallCells x.s cell

abbrev Board.table {x : Session} (b : x.Board) := packet x.R b.action b.cell
abbrev Board.word {x : Session} (b : x.Board) := b.table.encode

def initial (j : Fin x.t.rows) : x.Board where
  n := (x.t.orbit x.R j).rows
  action := (x.t.orbit x.R j).action
  cell := Tree.compress x.R (x.t.orbit x.R j).cell
  positive := x.t.orbit_positive x.R j
  bounded := Forest.orbit_le x.R x.t j
  transitive := x.t.orbit_transitive x.R j
  compatible := by
    rw [Tree.compress_exact]
    exact (x.t.orbit x.R j).compatible
  small := Tree.compress_small _ _

theorem initial_eq (j : Fin x.t.rows) :
    (Restrict.finish true ((x.t.orbit x.R j).packet x.R)).encode = (x.initial j).word :=
  congrArg Tables.Packet.encode (Restrict.finish_true x.R _)

end Session

variable {α : Type} {Γ : Context α} {x : α → Session}

theorem read (h : Word Γ (fun i => (x i).input)) :
    Base Γ x ∧ Num Γ (fun i => (x i).t.rows) := by
  let t := fun i => (x i).t.packet (x i).R
  have hs := Restrict.degree_num (t := t) h
  have hn := Restrict.rows_num (t := t) h
  have batch : Scan.Batch Γ (fun i => (t i).body.1) := Restrict.columns_word (t := t) h
  refine ⟨⟨hs,?_⟩,hn⟩
  apply (Word.congr (Direct.Extension.left hs hn batch))
  intro i
  change (Codec.permutation (x i).s).list.put
    (((x i).R.gens.map ((x i).R.action.prod (x i).t.action.toPerm)).map Prod.fst) = _
  rw [List.map_map]
  rfl

theorem initialWord (j : ∀ i, Fin (x i).t.rows)
    (h : Word Γ (fun i => (x i).input)) (pos : Num Γ (fun i => (j i).val)) :
    Word Γ (fun i => ((x i).initial (j i)).word) := by
  let z := fun i => Restrict.Job.ofInput (x i).R (x i).t (j i)
  exact (Restrict.Job.result_word (z := z) true (pos.put.append h)).congr
    (fun i => (x i).initial_eq (j i))

namespace Session.Board

variable {b : ∀ i, (x i).Board} (h : Word Γ (fun i => (b i).word))

include h

theorem rows : Num Γ (fun i => (b i).n) :=
  Restrict.rows_num (t := fun i => (b i).table) h

theorem columns : Scan.Batch Γ (fun i => (b i).table.body.1) :=
  Restrict.columns_word (t := fun i => (b i).table) h

theorem value (u v : ∀ i, Fin (b i).n)
    (hu : Num Γ (fun i => (u i).val)) (hv : Num Γ (fun i => (v i).val)) :
    Word Γ (fun i => (x i).reply ((b i).cell (u i) (v i))) :=
  Restrict.select_word (t := fun i => (b i).table) h (u := u) (v := v) hu hv

end Session.Board

end GI.Quartic.TableRAM

