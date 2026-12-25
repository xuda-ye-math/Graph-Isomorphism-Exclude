module

public import Isomorphism.First.Quartic.First.Linear.Jobs.Table.Lifted.Frame

@[expose] public section

/-!
# Decoding and advancing the lower packet

The first pair of endpoint lists determines the current factor.
A single list is discarded for the next command. Each list has
a count field even if it has no generators, so the end test is
exactly a test for an empty remaining word.
-/

noncomputable section

namespace GI.Quartic.TableRAM.Lifted.Cover.Traversal

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.ShortRead
open GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.Faithful GI.Tables GI.Tables.Fixed GI.Tables.Fixed.Radical
open GI.Quartic.TableRAM.Primitive
open GI.Vector.Homogeneous.Terminal
open Labelled.Subsets (Place Permit RunsAt)

open GI.RAM.First.Quartic.LabelStack
open GI.RAM.First.Labels (pair readPair writePair)
open Labelled

open GI.RAM.First.Affine.Upper (skip_word skips)

theorem empty_iff (z : Ground) (xs : Path z) :
    (names z xs).length = 0 ↔ xs = [] := by
  cases xs with
  | nil => simp [names]
  | cons y ys =>
    simp only [names,List.flatMap_cons,List.length_append,Codec.list,Codec.nat_length]
    constructor
    · intro e
      omega
    · intro e
      cases e

variable {α β : Type} {Γ : Context α} {z : α → Ground}

theorem next_word {B : ∀ i, Node (z i).y.x} {xs : ∀ i, Path (z i)}
    {packet : α → Bits}
    (tail : Word Γ (fun i => names (z i) (xs i)))
    (body : Word Γ (fun i => endpoints (z i) (B i) (xs i)))
    (hp : Word Γ packet) :
    Word Γ (fun i => start (input (z i) (B i) (xs i) (packet i))) := by
  have high := (Word.const Γ [false,false,false,false]).append hp
  have low := (Word.const Γ [false,false,false,true]).append (writePair body hp)
  apply (Word.iteEq tail.length (Num.const Γ 0) high low).congr
  intro i
  simp only [empty_iff,input]
  split <;> rfl

theorem initial_word (T : ∀ i, Prefix (Node.bot (z i).y.x) (z i).y.z.base)
    (series : Word Γ (fun i => Affine.series (T i))) {b : ∀ i, RowPacket (z i)}
    (hp : Word Γ (fun i => (b i).packet)) :
    Word Γ (fun i => (b i).entry (Node.bot (z i).y.x) (Affine.chain (T i))) := by
  have namesReady : Word Γ (fun i => names (z i) (Affine.chain (T i))) :=
    (series.afterFields (Num.const Γ 1)).congr (fun _ => Restrict.after_one _ _)
  exact next_word (z := z) (B := fun i => Node.bot (z i).y.x)
    (xs := fun i => Affine.chain (T i)) namesReady
    ((Num.const Γ 0).put.append namesReady) hp

theorem endpoint {B : ∀ i, Node (z i).y.x} {xs : ∀ i, Path (z i)}
    (k : Ready Γ z) (h : Word Γ (fun i => endpoints (z i) (B i) (xs i))) :
    PermList Γ (fun i => Affine.visible (B i)) ∧ Word Γ (fun i => names (z i) (xs i)) := by
  have rest : Word Γ (fun i => names (z i) (xs i)) :=
    (skip_word k.data.size h).congr (fun i => skips (z i).y.x.b _ _)
  exact ⟨(Restrict.before_word h rest).congr (fun _ => Restrict.before_append _ _),rest⟩

structure Parsed (Γ : Context α) {z : α → Ground} (u : ∀ i, Round (z i)) : Prop where
  visible : StageView Γ (fun i => (u i).x)
  rest : Word Γ (fun i => (u i).rest)
  tail : Word Γ (fun i => names (z i) (u i).xs)

variable {u : ∀ i, Round (z i)}

theorem parse (k : Ready Γ z) (h : Word Γ (fun i => (u i).packet)) :
    Parsed Γ u := by
  obtain ⟨hdr,hp⟩ := readPair h
  obtain ⟨lo,rest⟩ := endpoint (B := fun i => (u i).B) (xs := fun i => (u i).path) k hdr
  have next : Word Γ (fun i => (u i).rest) := by
    apply rest.congr
    intro i
    unfold Round.rest Round.path endpoints names
    rw [List.flatMap_cons]
    rfl
  obtain ⟨hi,tail⟩ := endpoint (B := fun i => (u i).U) (xs := fun i => (u i).xs) k next
  exact ⟨⟨Seen.ofPacket (b := fun i => (u i).p.board) k hp,lo,hi⟩,next,tail⟩

theorem Parsed.reindex (h : Parsed Γ u) (e : β → α) :
    Parsed (Γ.reindex e) (fun i => u (e i)) :=
  ⟨h.visible.weaken ⟨id,fun _ _ => rfl⟩,h.rest.reindex e,h.tail.reindex e⟩

theorem Parsed.next (h : Parsed Γ u) {p : ∀ i, RowPacket (z i)}
    (hp : Word Γ (fun i => (p i).packet)) :
    Word Γ (fun i => (p i).entry (u i).U (u i).xs) :=
  next_word (z := z) (B := fun i => (u i).U) (xs := fun i => (u i).xs) h.tail h.rest hp

end GI.Quartic.TableRAM.Lifted.Cover.Traversal


