module

public import Isomorphism.LogSquared.CircuitRAM.Registers
public import Isomorphism.LogSquared.QuotientRAM.GroupProgram

@[expose] public section

/-! # Constructive membership on the original permutation generators -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 480000
set_option maxRecDepth 4500

namespace GI.LogSquared.StraightLine

open GI.Sift
open scoped _root_.Classical

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.LogSquared.QuotientChief.Calculus (domain plain tables)

variable {m : ℕ} (s : List (Perm m)) (g : Perm m)

def target := if g ∈ listGroup s then g else 1

theorem inside : target s g ∈ listGroup s := by
  unfold target
  split
  · assumption
  · exact (listGroup s).one_mem

def logbook : List (Perm m) :=
  tape (domain m).D.ρ (List.finRange m) s (target s g)

theorem validated : Trace (stock {1} s) (logbook s g) :=
  (tape_trace (domain m).D.ρ (List.finRange m) s
    (isBase_of_faithful _ (domain m).D.faithful _ List.mem_finRange _) _ (inside s g)).1

def circuit : List Instruction := compile s (logbook s g) (validated s g)

/-- The program is always well formed. A failed test specifies the identity.
On success the last register equals the query itself. -/
theorem computed :
    LegalProgram s.length (circuit s g) ∧
    ∃ l, run s (circuit s g) = l ++ [target s g] := by
  refine ⟨bounded s _ (validated s g),?_⟩
  rw [circuit,writes]
  let v := domain m
  have h (xs : List v.X) (a : List v.G) (b : v.G) :
      ∃ l, walk v.D.ρ xs a b = b :: l := by
    cases xs <;> simp [walk]
  obtain ⟨l,e⟩ := h (List.finRange m) (strongList v.D.ρ (List.finRange m) s) (target s g)
  unfold logbook tape
  erw [e,List.reverse_cons,← List.append_assoc,← List.append_assoc]
  exact ⟨_,rfl⟩

variable {α : Type} {Γ : Context α} {n : α → ℕ}
    {l : ∀ a, List (Perm (n a))} {x : ∀ a, Perm (n a)}
    (hn : Num Γ n) (hl : PermList Γ l) (hx : Scan.Table Γ x)
include hn hl hx

theorem current : Scan.Table Γ (fun a => target (l a) (x a)) := by
  apply Word.congr (Word.iteEq (hl.member hx hn) (Num.const _ 1) hx (Scan.Table.identity hn))
  intro a
  simp only [target,bit_eq]
  split <;> rfl

theorem log_word : PermList Γ (fun a => logbook (l a) (x a)) := by
  let v := fun a => domain (n a)
  have ht : Scan.Table Γ (fun a => (v a).act (target (l a) (x a))) := by
    apply Word.congr (current hn hl hx)
    intro a
    simp only [v,QuotientChief.Calculus.act]
    rfl
  apply plain
  exact Wire.write v l (fun a => List.finRange (n a)) hn (tables hl)
    (Atom.Pointwise.all_points v hn) (fun a => target (l a) (x a)) ht

theorem circuit_word : Word Γ (fun a => formatGate.list.put (circuit (l a) (x a))) :=
  Wire.program_word hn hl (log_word hn hl hx) (fun a => validated (l a) (x a))

end GI.LogSquared.StraightLine
end
