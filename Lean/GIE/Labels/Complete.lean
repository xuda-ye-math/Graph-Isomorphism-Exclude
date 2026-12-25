module

public import GIE.Labels.Port
public import GIE.Backend.Identity
public import GIE.Machine.Pair

@[expose] public section

/-! # Restoring both boundary groups even on a negative comparison -/

noncomputable section
namespace GIE.Labels.Port

open GI GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image
open GI.RAM.First.Quartic.LabelScheme GI.RAM.First.Labels
open GIE.Wire

variable {α : Type} {Γ : Context α} {n m : α → ℕ}
open GI.RAM.First.Quartic.Inflation GIE.Arrays GIE.Machine GI.FiniteAlgebra.Transport

open GIE.Machine GI.LogSquared.Feedback

variable (L : Port)

def fiber (z : Instance) : Fiber {g | Matches z.left z.right g} (z.b*z.b) :=
  ⟨L.answer z,L.exact z,L.short z⟩

def selfPair {b : ℕ} (X : List (Row b)) : Instance := ⟨b,X,X⟩

def group {b : ℕ} (X : List (Row b)) := Solvable.generators (L.answer (selfPair X))

theorem generates {b : ℕ} (X : List (Row b)) : Generates X (L.group X) := by
  have h := (L.fiber (selfPair X)).stabilizer (Matches.refl X)
  exact ⟨h.1,Subgroup.ext h.2⟩

def full (z : Instance) : FullReply z.b :=
  ⟨(L.answer z).map GeneratorCoset.rep,L.group z.left,L.group z.right⟩

theorem full_correct (z : Instance) : Correct z.left z.right (L.full z) := by
  have t := (L.fiber z).witness
  refine ⟨?_,Option.map_eq_none_iff.trans t.2,L.generates z.left,L.generates z.right⟩
  intro f h
  obtain ⟨x,e,rfl⟩ := Option.map_eq_some_iff.mp h
  exact t.1 x e

theorem list_read {r : ∀ i, Candidate.Result (n i)} (b : Num Γ n)
    (w : Word Γ (fun i => Candidate.record (r i))) :
    PermList Γ (fun i => Solvable.generators (r i)) := by
  have h := (Solvable.parts (fun i => MonoidHom.id (Maps (n i))) r b w).1
  exact Word.congr h fun _ => by simp

theorem rep_read {r : ∀ i, Candidate.Result (n i)} (b : Num Γ n)
    (w : Word Γ (fun i => Candidate.record (r i))) :
    Word Γ (fun i => (Codec.answer (n i)).put ((r i).map GeneratorCoset.rep)) := by
  have a := Solvable.absent (fun i => MonoidHom.id (Maps (n i))) r w
  have t := (Solvable.parts (fun i => MonoidHom.id (Maps (n i))) r b w).2
  apply (Word.iteEq a (Num.const Γ 1) (Word.bit Γ false) ((Word.bit Γ true).append t)).congr
  intro i
  cases e : r i <;> simp [e,bit,Solvable.representative,Codec.answer,Codec.option]

theorem saved (z : Instance → Instance) (t : Transform Instance.input (fun i => (z i).input))
    (b : ∀ i, (z i).b = i.b) :
    Routine 0 (fun i => L.price i.b) Instance.input
      (fun i => pair (Codec.nat.put i.b) (Candidate.record (L.answer (z i)))) := by
  have h := ((L.run.pull z).reserve 1).raise
    (e := fun i => L.price i.b) (fun i => by simp [b])
  exact h.call (fun i => Codec.nat.put i.b) (fun _ w => (readNat w).1.put) t

theorem run_full : Routine 0 (fun i => L.price i.b) Instance.input
    (fun i => (Codec.fullReply i.b).put (L.full i)) := by
  have a := L.saved id (fun _ h => h) (fun _ => rfl)
  have l := L.saved (fun i => selfPair i.left) (fun _ h => by
    obtain ⟨b,x,_⟩ := read_input h
    exact b.put.append (writePair x x)) (fun _ => rfl)
  have r := L.saved (fun i => selfPair i.right) (fun _ h => by
    obtain ⟨b,_,y⟩ := read_input h
    exact b.put.append (writePair y y)) (fun _ => rfl)
  apply ((a.reserve 1).both ((l.reserve 2).both (r.reserve 2))).post
  intro α Γ f w
  obtain ⟨x,t⟩ := readPair w
  obtain ⟨y,z⟩ := readPair t
  obtain ⟨b,d⟩ := readPair x
  have n : Num Γ (fun i => (f i).b) := b.headField.congr fun i => by
    simpa using field_zero (f i).b []
  exact (rep_read (r := fun i => L.answer (f i)) n d).append
    (Word.append (list_read (r := fun i => L.answer (selfPair (f i).left)) n (readPair y).2)
      (list_read (r := fun i => L.answer (selfPair (f i).right)) n (readPair z).2))

end GIE.Labels.Port
