module

public import GIE.Descent.PacketRead

@[expose] public section

/-! # Polynomial preparation of the paid tuple request on the original points -/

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

namespace Step

variable {q : α → Step}

def input (q : Step) :=
  Codec.nat.put q.b ++ pair ((Codec.permutation q.b).list.put q.gens)
    (pair (description q.s) (pair (records Row.encode q.X)
      (pair (records Row.encode q.Y) (Candidate.record (some q.z)))))

structure Given (Γ : Context α) (q : α → Step) : Prop where
  degree : Num Γ (fun i => (q i).b)
  list : PermList Γ (fun i => (q i).gens)
  mark : Shown Γ (fun i => (q i).s)
  left : ReadList Γ (fun i => (q i).X)
  right : ReadList Γ (fun i => (q i).Y)
  solution : Candidate.Known Γ (fun i => (q i).z)

theorem read (h : Word Γ (fun i => (q i).input)) : Given Γ q := by
  obtain ⟨d,w⟩ := readNat h
  obtain ⟨a,w⟩ := readPair w
  obtain ⟨x,w⟩ := readPair w
  obtain ⟨l,w⟩ := readPair w
  obtain ⟨r,z⟩ := readPair w
  exact ⟨d,a,.read x,l,r,Candidate.read d z⟩

theorem Given.write (h : Given Γ q) : Word Γ (fun i => (q i).input) :=
  h.degree.put.append (writePair h.list (writePair h.mark.write
    (writePair h.left (writePair h.right (Candidate.write h.solution)))))

theorem Given.ask (h : Given Γ q) : Word Γ (fun i => (q i).call.input) := by
  let l i := (q i).z.generators
  let n i := (acting (l i)).gens.length
  let z (y : Pos n) := (acting (l y.1)).gens.get y.2
  have a := present h.degree h.solution.list
  have u := mapped_entry (fun i => (acting (l i)).gens)
    (fun i => (acting (l i)).embedding) a.perms h.degree
  have r := letters_table (z := z) (B := fun y => (q y.1).stable)
    (h.degree.liftFin n) (h.list.liftFin n) (h.left.liftFin n) (h.mark.lift n) u
  have v := marker_table (z := z) (B := fun y => (q y.1).stable)
    (h.degree.liftFin n) (h.list.liftFin n) (h.left.liftFin n) u
  have m := h.left.count.add (.const Γ 1)
  have size := m.mul h.mark.size
  have j := Tuples.Request.Visible.write (x := fun i => (q i).request)
    ⟨a,size,m,h.mark.width,
      Atom.Probe.mapTables (l := fun i => (acting (l i)).gens)
        (fun i => letters (q i).s (q i).stable) a.count r,
      Atom.Probe.mapTables (l := fun i => (acting (l i)).gens)
        (fun i => marker (q i).stable) a.count v,
      packets h.degree h.list h.left h.mark h.left (Scan.Table.identity h.degree),
      packets h.degree h.list h.left h.mark h.right (h.solution.rep.inv h.degree)⟩
  exact writePair j (writePair h.solution.rep (writePair (Scan.Table.identity size)
    (Scan.Table.identity m)))

def output (S : CoprimeSolver) (q : Step) := Candidate.record (q.solve S).answer

theorem program {S : CoprimeSolver} {d : ℕ}
    (h : Routine d (fun q : Tuples.Request.Coset => q.q.t) Tuples.Request.Coset.input
      (fun q => q.output S)) :
    Routine d (fun q => max 5 q.b) input (output S) :=
  (h.pull call).pre fun f w => (read (q := f) w).ask

end Step

end GIE.Descent
