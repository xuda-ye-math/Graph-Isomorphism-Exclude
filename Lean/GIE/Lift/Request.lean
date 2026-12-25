module

public import GIE.Lift.Words

@[expose] public section

/-! # From a candidate coset to a weighted comparison in a copied action -/

noncomputable section
namespace GIE.Lift

open GI GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image
open GI.RAM.First.Quartic.LabelScheme GI.RAM.First.Labels
open GIE.Wire

variable {α : Type} {Γ : Context α} {n m : α → ℕ}
open GI.RAM.First.Quartic.Inflation GIE.Arrays GIE.Machine GI.FiniteAlgebra.Transport

variable {t : α → ℕ}
open GIE.Transport GIE.Occurrences GIE.Records GIE.Columns Equiv GI.RAM.Quartic
variable {k : α → ℕ}

namespace Batch

def input (b : Batch) :=
  Codec.nat.put b.n ++ (Codec.nat.put b.t ++ (Codec.nat.put b.k ++
    pair (Candidate.word (some b.old)) (pair (labels b.F) (labels b.G))))

structure Visible (Γ : Context α) (x : α → Batch) : Prop where
  size : Num Γ (fun i => (x i).n)
  degree : Num Γ (fun i => (x i).t)
  width : Num Γ (fun i => (x i).k)
  old : Candidate.Known Γ (fun i => (x i).old.z)
  left : Given Γ (fun i => (x i).F)
  right : Given Γ (fun i => (x i).G)

variable {x : α → Batch}

theorem visible (h : Word Γ (fun i => (x i).input)) : Visible Γ x := by
  obtain ⟨a,y⟩ := readNat h
  obtain ⟨b,y⟩ := readNat y
  obtain ⟨c,y⟩ := readNat y
  obtain ⟨d,y⟩ := readPair y
  exact ⟨a,b,c,Candidate.live (a := fun i => (x i).old) a d,(readPair y).1,(readPair y).2⟩

theorem pack (a : Num Γ (fun i => (x i).n)) (b : Num Γ (fun i => (x i).t))
    (c : Num Γ (fun i => (x i).k)) (d : Word Γ (fun i => Candidate.word (some (x i).old)))
    (f : Given Γ (fun i => (x i).F)) (g : Given Γ (fun i => (x i).G)) :
    Word Γ (fun i => (x i).input) :=
  a.put.append (b.put.append (c.put.append (writePair d (writePair f g))))

theorem ask : Transform input (fun b => b.task.input) := by
  intro α Γ x w
  have a := visible (x := x) w
  let D i := (x i).old.acting (x i).bound
  have h : Present Γ D := ⟨a.degree,a.size,Word.congr a.old.list fun i => by
    dsimp [D]
    rw [Candidate.generated]⟩
  let k i := (D i).gens.length
  have e := mapped_entry (fun i => (D i).gens) (fun i => (D i).embedding) h.perms h.degree
  have p := Atom.Probe.mapTables (l := fun i => (D i).gens)
    (fun i g => Tuples.expand (x i).k ((D i).embedding g)) h.count
    (Tuples.expand_word (h.degree.liftFin k) (a.width.liftFin k) e)
  exact writePair (Rows.Visible.write (x := fun i => (x i).task.q)
    ⟨h,a.width.mul a.size,p,weighted a.size a.left,weighted a.size a.right⟩)
    (writePair a.old.rep (Tuples.expand_word a.size a.width a.old.rep))

end Batch

end GIE.Lift
