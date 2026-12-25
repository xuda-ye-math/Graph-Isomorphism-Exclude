module

public import GIE.Selection.Trials

@[expose] public section

/-! # Both refinement calls are paid from the expanded parameter word -/

noncomputable section
namespace GIE.Selection

open GI GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image
open GI.RAM.First.Quartic.LabelScheme GI.RAM.First.Labels
open GI.RAM.First.Quartic.Inflation GIE.Arrays GIE.Machine GI.FiniteAlgebra.Transport
open GIE.Wire GIE.Transport GIE.Records GIE.Columns Equiv GI.RAM.Quartic
open GIE.Labels GIE.Closure GIE.Boundary GIE.Pieces

variable {α : Type} {Γ : Context α} {n m : α → ℕ}
open GIE.Anchors
open scoped Classical

variable {A B : ∀ i, Piece (n i)} {b t k : α → ℕ} {x y : ∀ i, Fin (n i)}
  {a : ∀ i, Code (n i) (k i)}

namespace Request

def input (u : Request) := Codec.nat.put u.k ++ (Codec.nat.put u.size ++ u.toTest.input)

structure Known (Γ : Context α) (f : α → Request) : Prop where
  length : Num Γ (fun i => (f i).k)
  cap : Num Γ (fun i => (f i).size)
  basic : Cores.Test.Known Γ (fun i => (f i).toTest)

variable {f : α → Request}

theorem Known.write (h : Known Γ f) : Word Γ (fun i => (f i).input) :=
  h.length.put.append (h.cap.put.append h.basic.write)

theorem read (w : Word Γ (fun i => (f i).input)) : Known Γ f := by
  obtain ⟨k,w⟩ := readNat w
  obtain ⟨v,w⟩ := readNat w
  exact ⟨k,v,Cores.Test.read w⟩

abbrev Tests := Positions width
abbrev tape := Machine.indexed input width

theorem launch : Transform tape (fun z => (z.1.start z.2).input) := by
  intro α Γ f w
  obtain ⟨j,w⟩ := readNat w
  have a := read (f := fun i => (f i).1) w
  have q := witness_num a.basic.right a.basic.degree a.length a.cap
  exact Lift.Expansion.Visible.write (u := fun i => (f i).1.start (f i).2)
    ⟨a.basic.size,a.basic.degree,
      initial_visible (a := fun i => (f i).2) a.basic.left a.length a.cap j,
      initial_visible (a := fun i => witness (f i).1.B (f i).1.t (f i).1.k)
        a.basic.right a.length a.cap q,
      unit_word _ a.basic.size⟩

theorem routine {R : CoprimeSolver} (h : SubsetProgram 20 R) {d : ℕ} :
    Routine d (fun z : Tests => z.1.t) tape (fun z => Candidate.word (z.1.pools R z.2)) := by
  have s := (expansion_service h).pull (fun z : Tests => z.1.start z.2)
  have v := (expansion_service h).pull (fun z : Tests => z.1.finish R z.2)
  refine ((s.reserve (d+1)).call tape (Transform.refl _) launch).trans ((v.reserve d).pre ?_)
  intro α Γ f w
  obtain ⟨l,y⟩ := readPair w
  have a := read (f := fun i => (f i).1) (readNat l).2
  exact Lift.Expansion.Visible.write (u := fun i => (f i).1.finish R (f i).2)
    ⟨a.basic.size,a.basic.degree,whole_seen a.basic.left a.basic.degree a.length a.cap,
      whole_seen a.basic.right a.basic.degree a.length a.cap,y⟩

end Request

end GIE.Selection
