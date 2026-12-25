module

public import GIE.Descent.Program
public import GIE.Backend.Identity
public import GIE.Machine.Pair

@[expose] public section

/-! # Two charged tuple calls compute a short subgroup and its exact list coset -/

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

theorem unit_list (hb : Num Γ b) : ReadList Γ (fun i => [unitRow (b i)]) := by
  have h : ReadRow Γ (fun i => unitRow (b i)) :=
    ⟨.const _ [],.const _ (Binary.code 1),PermList.empty b,Scan.Table.identity hb⟩
  apply Wire.Records.build (Num.const Γ 1)
  exact (h.write.liftFin (fun _ => 1)).congr fun z => by
    have e : z.2 = ⟨0,by simp⟩ := Fin.ext (by have := z.2.isLt; simp at this; omega)
    simp [e]

namespace Step

variable (q : Step) (S : CoprimeSolver)

def aux := stabilizer q.gens q.s

theorem aux_input : Transform input (fun q => q.aux.input) := by
  intro α Γ e w
  have h := read (q := e) w
  exact Given.write (q := fun i => (e i).aux)
    ⟨h.degree,h.list,h.mark,unit_list h.degree,unit_list h.degree,h.list,
      Scan.Table.identity h.degree⟩

def next := Solvable.generators (q.aux.solve S).answer

theorem next_spec : (q.next S).length ≤ q.b*q.b ∧ listGroup (q.next S) = q.s.fixes := by
  obtain ⟨d,r⟩ := (q.aux.solve S).stabilizer (Carries.refl _ _)
  exact ⟨d,Subgroup.ext fun g => (r g).trans (single q.s.fixes g)⟩

def value := pair ((Codec.permutation q.b).list.put (q.next S)) (output S q)


theorem take_list {r : ∀ i, Candidate.Result (b i)} (hb : Num Γ b)
    (w : Word Γ (fun i => Candidate.record (r i))) :
    PermList Γ (fun i => Solvable.generators (r i)) := by
  have a := (Solvable.parts (fun i => MonoidHom.id (Map (b i))) r hb w).1
  exact Word.congr a (fun i => by simp)

def only (S : CoprimeSolver) (u : Step) :=
  (Codec.permutation u.b).list.put (Solvable.generators (u.solve S).answer)

theorem extract {S : CoprimeSolver} {d : ℕ}
    (h : Routine (d+1) (fun q : Step => max 5 q.b) input (output S)) :
    Routine d (fun q : Step => max 5 q.b) input (only S) := by
  refine (h.call input (z := input) (fun _ w => w) (fun _ w => w)).post ?_
  intro α Γ e w
  obtain ⟨u,v⟩ := readPair w
  exact take_list (r := fun i => ((e i).solve S).answer) (read (q := e) u).degree v

theorem run {S : CoprimeSolver} {d : ℕ}
    (h : Routine (d+2) (fun q : Step => max 5 q.b) input (output S)) :
    Routine d (fun q : Step => max 5 q.b) input (fun q => q.value S) := by
  have f : Routine (d+1) (fun q : Step => max 5 q.b) input (fun q => only S q.aux) :=
    ((extract h).pull aux).pre aux_input
  exact Routine.both f (h.limit (by omega))

end Step

end GIE.Descent
