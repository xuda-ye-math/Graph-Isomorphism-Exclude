module

public import GIE.Descent.Iterate
public import GIE.Subsets.State
public import GIE.Machine.For

@[expose] public section

/-! # An explicit state bound independent of certificate size and iteration number -/

noncomputable section
namespace GIE.Descent

open GI GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image
open GI.RAM.First.Quartic.LabelScheme GI.RAM.First.Labels
open GIE.Wire

variable {α : Type} {Γ : Context α} {n m : α → ℕ}
open GI.RAM.First.Quartic.Inflation GIE.Arrays GIE.Machine GI.FiniteAlgebra.Transport

variable {t : α → ℕ}
open GIE.Transport GIE.Columns Equiv GI.RAM.Quartic
variable {k : α → ℕ}
variable {b : α → ℕ} {G H : α → Type} [∀ i, Group (G i)] [∀ i, Group (H i)]
open GIE.Labels GIE.Closure
open GIE.Records (Weighted)
variable {X Y : ∀ i, List (Row (b i))} {l : ∀ i, List (Map (b i))}
  {f g : ∀ i, Map (b i)} {j : ∀ i, Slot (X i)} {s : ∀ i, Stamp (listGroup (l i))}

open GI.LogSquared.Feedback

theorem overwrite (h : ReadList Γ X) (a : PermList Γ l) :
    ReadList Γ (fun i => (X i).map (setGroup (l i))) := by
  let m i := (X i).length
  have w := read_list h
  exact h.map (B := fun i => Row (b i)) (g := fun _ => Row.encode)
    (fun i => setGroup (l i)) (writePair w.color (writePair w.weight (writePair (a.liftFin m) w.rep)))

namespace Task

variable {q : α → Task}

structure Given (Γ : Context α) (q : α → Task) : Prop where
  degree : Num Γ (fun i => (q i).b)
  target : PermList Γ (fun i => (q i).theta)
  left : ReadList Γ (fun i => (q i).X)
  right : ReadList Γ (fun i => (q i).Y)

theorem read (h : Word Γ (fun i => (q i).input)) : Given Γ q := by
  obtain ⟨hb,w⟩ := readNat h
  obtain ⟨a,t⟩ := readPair w
  obtain ⟨v,d⟩ := readPair t
  exact ⟨hb,a,v,d⟩

theorem Given.write (h : Given Γ q) : Word Γ (fun i => (q i).input) :=
  h.degree.put.append (writePair h.target (writePair h.left h.right))

theorem Given.seed_word (h : Given Γ q) : Word Γ (fun i => Candidate.record (q i).seed) := by
  have l := Affine.ShortDomain.swaps h.degree
  have a := matches_bit h.degree (overwrite h.left l) (overwrite h.right l)
    (Scan.Table.identity h.degree)
  have t : Truth Γ (fun i => (q i).ok) := Truth.iff a fun i => by
    rw [convert,GI.Tables.swaps_generate]; rfl
  have v := Candidate.write (z := fun i => (⟨GI.Tables.swaps (q i).b,1⟩ :
    GeneratorCoset (Map (q i).b))) (Γ := Γ) ⟨l,Scan.Table.identity h.degree⟩
  apply (Word.iteEq t (Num.const Γ 1) v (Word.bit Γ false)).congr
  intro i
  by_cases e : (q i).ok <;> simp [seed,e,bit]
  rfl

theorem count_num : Count input count := by
  intro α Γ e w
  have b := (read (q := e) w).degree
  exact (b.mul b).add (.const Γ 1)

def capacity (q : Task) := 2*(q.b+2)^5 + 1 + (q.b+2)^5

theorem capacity_num : Count input capacity := by
  intro α Γ e w
  have v := (read (q := e) w).degree.add (.const Γ 2)
  have t := (((v.mul v).mul v).mul v).mul v
  exact ((((Num.const Γ 2).mul t).add (.const Γ 1)).add t).congr fun _ => by
    unfold capacity
    simp only [pow_succ,pow_zero,one_mul]

end Task

namespace Node

variable {q : Task}

def word (n : Node q) :=
  pair ((Codec.permutation q.b).list.put n.gens) (Candidate.record n.fiber.answer)

theorem size (n : Node q) : n.word.length ≤ q.capacity := by
  have a := Faithful.Payload.list_length n.gens (by rw [pow_two]; exact n.short)
  have c := Faithful.Payload.polynomial q.b
  have d : (Candidate.record n.fiber.answer).length ≤ (q.b+2)^5 :=
    Subsets.cap (MonoidHom.id _) n.fiber
  rw [word,pair_length,Task.capacity]
  omega

end Node

theorem init : Transform Task.input (fun q => q.start.word) := by
  intro α Γ e w
  have h := Task.read (q := e) w
  exact writePair (Affine.ShortDomain.swaps h.degree) h.seed_word

end GIE.Descent
