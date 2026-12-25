module

public import Isomorphism.First.Quartic.First.Linear.Jobs.Table.Abelian.Traversal.Parse

@[expose] public section

/-!
# The three loop counters and the queue

The queue stores each pair of parent indices and a single trial
index. Its common header carries the previous row packet. Neither
the child packets nor their replies are known on entry.
-/

noncomputable section

namespace GI.Quartic.TableRAM.Primitive.Abelian.Traversal

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.ShortRead
open GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.Faithful GI.Tables GI.Tables.Fixed GI.Tables.Fixed.Radical
open Labelled.Subsets (Place Permit RunsAt)

open GI.RAM.First.Quartic.LabelStack
open GI.RAM.First.Labels (pair readPair writePair)
open Labelled

variable {r : Rates} {a : ℕ}

open GI.RAM.First.Quartic.LowerOps (flat)
open GI.RAM.First.Labels (readNat)

def ticket {m q : ℕ} (j : Triples.Id m q) :=
  Codec.nat.put j.1.1.val ++ (Codec.nat.put j.1.2.val ++ (Codec.nat.put j.2.val ++ []))

def tickets (m q : ℕ) := frames ticket (Triples.jobs m q)

theorem ticket_size {m q : ℕ} (j : Triples.Id m q) : (ticket j).length ≤ m+m+q := by
  simp only [ticket,List.length_append,Codec.nat_length,List.length_nil]
  omega

theorem tickets_size (m q : ℕ) : (tickets m q).length ≤ m*m*q*(2*(m+m+q)+1) := by
  rw [← Triples.length]
  exact frames_bound _ _ _ (fun j _ => ticket_size j)

variable {α : Type} {Γ : Context α} {m q : α → ℕ}

theorem counters {j : ∀ i, Triples.Id (m i) (q i)} (hw : Word Γ (fun i => ticket (j i))) :
    Num Γ (fun i => (j i).1.1.val) ∧ Num Γ (fun i => (j i).1.2.val) ∧
      Num Γ (fun i => (j i).2.val) := by
  obtain ⟨ha,h⟩ := readNat hw
  obtain ⟨hb,h⟩ := readNat h
  exact ⟨ha,hb,(readNat h).1⟩

theorem ticket_word (a b : ∀ i, Fin (m i)) (j : ∀ i, Fin (q i))
    (ha : Num Γ (fun i => (a i).val)) (hb : Num Γ (fun i => (b i).val))
    (hj : Num Γ (fun i => (j i).val)) :
    Word Γ (fun i => Driver.frame (ticket ((a i,b i),j i))) :=
  First.Listed.Pack.frame_word (ha.put.append (hb.put.append (hj.put.append (Word.const Γ []))))

theorem tickets_word (hm : Num Γ m) (hq : Num Γ q) :
    Word Γ (fun i => tickets (m i) (q i)) := by
  let v := fun (i : α) (a b : Fin (m i)) (j : Fin (q i)) => Driver.frame (ticket ((a,b),j))
  let w := fun i a b => (List.finRange (q i)).flatMap (v i a b)
  let row := fun i a => (List.finRange (m i)).flatMap (w i a)
  let n := fun i : Σ i, Fin (m i) => m i.1
  let l := fun i : Σ i, Fin (n i) => q i.1.1
  have seen : Word Γ (fun i => (List.finRange (m i)).flatMap (row i)) := by
    apply flat hm row
    apply flat (hm.liftFin m) (fun i => w i.1 i.2)
    apply flat ((hq.liftFin m).liftFin n) (fun i => v i.1.1 i.1.2 i.2)
    exact ticket_word (Γ := ((Γ.bindFin m).bindFin n).bindFin l)
      (m := fun i => m i.1.1.1) (q := fun i => q i.1.1.1) (fun i => i.1.1.2) (fun i => i.1.2) Sigma.snd
      (((Num.finIndex Γ m).liftFin n).liftFin l)
      ((Num.finIndex (Γ.bindFin m) n).liftFin l) (Num.finIndex _ l)
  apply seen.congr
  intro i
  simp only [tickets,frames,Triples.jobs,Tables.Layer.pairs,List.product,
    List.flatMap_assoc,List.flatMap_map]
  rfl

namespace Round

variable {z : Ground r a} (u : Round z)

abbrev waiting := u.sent (tickets u.x.m u.x.L.reps.length)
abbrev received (D : z.At u.U) := queue u.packet u.slotHeader (u.x.replies D) []

theorem slot_eq (j : u.x.Slot) : u.slotHeader ++ ticket j = true :: pair u.packet (ticket j) := by
  simp only [slotHeader,pair,List.cons_append,List.append_nil]

end Round

theorem begin_queue {z : α → Ground r a} {u : ∀ i, Round (z i)}
    (k : Ready Γ z) (w : Word Γ (fun i => (u i).packet)) :
    Word Γ (fun i => (u i).waiting) := by
  have h := (parse (u := u) k w).visible
  exact Labelled.Interpreter.queued w ((Word.bit Γ true).append (writePair w (Word.const _ [])))
    (Word.const _ []) (tickets_word h.m h.reps)


end GI.Quartic.TableRAM.Primitive.Abelian.Traversal

