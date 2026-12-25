module

public import GIE.Restriction.Program

@[expose] public section

/-! # The order check shared by both seed encodings -/

noncomputable section
namespace GIE.Restriction

open GI GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image
open GI.RAM.First.Quartic.LabelScheme GI.RAM.First.Labels
open GI.RAM.First.Quartic.Inflation GIE.Arrays GIE.Machine GI.FiniteAlgebra.Transport
open GIE.Transport GIE.Records GIE.Columns Equiv GI.RAM.Quartic
open GIE.Lift GIE.Closure GIE.Boundary GIE.Wire
open scoped Classical

variable {α : Type} {Γ : Context α} {n : α → ℕ}

def packet (r s : ℕ) (body : Bits) :=
  Codec.nat.put r ++ (Codec.nat.put s ++ body)

inductive Job (X : Type) where
  | common (u : X)
  | mismatch (r s : ℕ) (h : r ≠ s) (body : Bits)

namespace Job

variable {X : Type} (n : X → ℕ) {d : X → ℕ} {x y : X → Bits}

def r : Job X → ℕ
  | common u => n u
  | mismatch i _ _ _ => i

def s : Job X → ℕ
  | common u => n u
  | mismatch _ j _ _ => j

def degree (d : X → ℕ) : Job X → ℕ
  | common u => d u
  | mismatch .. => 0

def body (x : X → Bits) : Job X → Bits
  | common u => x u
  | mismatch _ _ _ b => b

def word (x : X → Bits) (j : Job X) := packet (j.r n) (j.s n) (j.body x)

def value (y : X → Bits) : Job X → Bits
  | common u => y u
  | mismatch .. => [false]

def same (j : Job X) := j.r n = j.s n

def extract : Subtype (same n) → X
  | ⟨common u,_⟩ => u
  | ⟨mismatch _ _ h _,e⟩ => False.elim (h e)

theorem back (i : Subtype (same n)) : common (extract n i) = i.val := by
  rcases i with ⟨j,e⟩
  cases j with
  | common u => rfl
  | mismatch _ _ h _ => exact (h e).elim

theorem test : Condition (word n x) (same n) := by
  intro α Γ f w
  obtain ⟨a,b⟩ := readNat w
  exact Truth.num a (readNat b).1

theorem run (h : Routine 16 d x y) : Routine 16 (degree d) (word n x) (value y) := by
  apply Routine.branch (same n) (test n)
  · have k := h.pull (extract n)
    have e : d ∘ extract n = (fun i : Subtype (same n) => i.val.degree d) :=
      funext fun i => congrArg (degree d) (back n i)
    rw [e] at k
    refine (k.pre ?_).congr (fun i => congrArg (value y) (back n i))
    intro α Γ f w
    exact (readNat (readNat w).2).2.congr fun i => congrArg (body x) (back n (f i)).symm
  · apply Routine.poly
    intro α Γ f _
    apply (Word.bit Γ false).congr
    intro i
    rcases f i with ⟨i,e⟩
    cases i with
    | common _ => exact (e rfl).elim
    | mismatch _ _ _ _ => rfl

open GI.LogSquared.Feedback

theorem guarded (h : Routine 16 d x y) :
    ∃ (p : RAM.Program) (a b : ℕ),
      (∀ q, RAM.RunsIn p (packet (n q) (n q) (x q)) (y q)
        (LogSquaredBudget a b (packet (n q) (n q) (x q)).length (d q))) ∧
      (∀ i j, i ≠ j → ∀ w, IsEmpty (Fin i ≃ Fin j) ∧
        RAM.RunsIn p (packet i j w) [false] (LogSquaredBudget a b (packet i j w).length 0)) := by
  obtain ⟨p,a,b,v⟩ := standalone (k := 16) (N := fun i : Job X => (i.word n x).length)
    (d := degree d) (x := word n x) (y := value y) (run n h) (fun _ => le_rfl)
  refine ⟨p,a,b,fun q => v (.common q),fun i j e w =>
    ⟨⟨fun f => e ?_⟩,v (.mismatch i j e w)⟩⟩
  simpa using Fintype.card_congr f

end Job

end GIE.Restriction
