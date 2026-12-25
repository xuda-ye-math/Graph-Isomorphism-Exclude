module

public import GIMachine.First.Affine.Transversal.Conjugation
public import GIMachine.First.Restrict.Select
public import GIMachine.First.Align.Project
public import GIMachine.First.Align.Transport

@[expose] public section

/-!
# A lifted chief layer and its visible table

Every operation uses the same ordering of the lifts, the generator pairs
and the cells. The numbers of rows, parent classes and conjugation labels
may all differ from the degree of the faithful action.
-/

namespace GI.RAM.First.Quartic.LowerOps

open Formula GI.Tables GI.Faithful
open Affine.Transversal (Job)

def answer (z : Job) (c : Answer z.H) : Bits :=
  (Payload.cosetCodec z.s).option.put (c.map (GeneratorCoset.project z.v))

def answers (z : Job) (l : List (Answer z.H)) : Bits :=
  (Payload.cosetCodec z.s).option.list.put
    (l.map (fun c => c.map (GeneratorCoset.project z.v)))

def cells (z : Job) : Matrix z.s z.n :=
  fun i j => (z.c i j).map (GeneratorCoset.project z.v)

def source (z : Job) : Tables.Packet :=
  ⟨z.s, z.n, z.gens.map z.col, cells z⟩

def parentHeader (z : Job) : Bits :=
  Request.header (z.gens.map (z.v.prod z.p.action.toPerm))

def conjHeader (z : Job) : Bits :=
  Request.header (z.gens.map (z.v.prod z.conj.toPerm))

structure Data {α : Type} (Γ : Context α) (z : α → Job) : Prop extends
    Affine.Transversal.Data Γ z where
  matrix : Word Γ (fun i => (Packet.matrixCodec (z i).s (z i).n).put (cells (z i)))

namespace Data

open Affine.Transversal

variable {α β : Type} {Γ : Context α} {Δ : Context β} {z : α → Job}

theorem pull (h : Data Γ z) (e : β → α) (r : Γ.Key → Δ.Key)
    (he : ∀ i b, Δ.val (r i) b = Γ.val i (e b)) :
    Data Δ (fun b => z (e b)) :=
  ⟨h.toData.pull e r he, h.matrix.pull e r he⟩

theorem liftFin (h : Data Γ z) (m : α → ℕ) :
    Data (Γ.bindFin m) (fun b => z b.1) :=
  h.pull Sigma.fst some (fun _ _ => rfl)

theorem packet (h : Data Γ z) :
    Word Γ (fun i => (source (z i)).encode) :=
  h.size.put.append (h.rows.put.append (Word.append h.ambient h.matrix))

theorem cell (h : Data Γ z) {a b : ∀ i, Fin (z i).n}
    (ha : Num Γ (fun i => (a i).val)) (hb : Num Γ (fun i => (b i).val)) :
    Word Γ (fun i => answer (z i) ((z i).c (a i) (b i))) :=
  Restrict.select_word (t := fun i => source (z i)) h.packet (u := a) (v := b) ha hb

theorem lifts (h : Data Γ z) :
    Affine.Transversal.Columns Γ z (fun a => (z a).reps) :=
  Affine.Transversal.lifts h.toData

theorem count (h : Data Γ z) :
    Num Γ (fun a => (z a).reps.length) :=
  Affine.Transversal.count h.lifts

theorem conjColumns (h : Data Γ z) :
    Scan.Batch Γ (fun i => (z i).gens.map ((z i).v.prod (z i).conj.toPerm)) :=
  conjugation h.toData

theorem conjHeader (h : Data Γ z) :
    Word Γ (fun i => LowerOps.conjHeader (z i)) :=
  h.size.put.append (h.count.put.append h.conjColumns)

end Data

end GI.RAM.First.Quartic.LowerOps
