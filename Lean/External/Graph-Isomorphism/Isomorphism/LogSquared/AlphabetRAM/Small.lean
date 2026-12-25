module

public import Isomorphism.LogSquared.AlphabetRAM.Permutation
public import Isomorphism.LogSquared.AlphabetRAM.Size
public import Isomorphism.LogSquared.CoreRAM.Uniform

@[expose] public section

/-! # Explicit listing and transport of the entire small alphabet -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 4500

namespace GI.LogSquared.Alphabet
open GI.LogSquared.QuotientChief
open GI.LogSquared.Wide.Wire.CoordinatePlay (large)
open GI.Tables.Fixed.Recognition
open GI.RAM.First.Affine.Chart
open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.First.Labels
open GI.Faithful GI.Vector.Affine GI.FiniteAlgebra GI.Service
open GI.RAM.First.Quartic.Inflation
open GI.Vector.Affine.Frame.Chief GI.RAM.Quartic
open scoped _root_.Classical

variable {m k : ℕ} (c : Cover (Fin m))


namespace Elements

open GI.LogSquared.Wide.BuildChain GI.Tables.Fixed
open GI.RAM.First.Quartic.Inflation.Affine.Nonprincipal

open GI.LogSquared.CoreRAM

structure Request where
  m : ℕ
  k : ℕ
  c : Cover (Fin m)
  d : Cover (Fin k)
  a : Arrow c d
  t : ℕ
  simple : IsSimpleGroup c.denote
  perfect : Group.IsPerfect c.denote
  sectionBound : EmbedsSym t c.denote
  useElements : ¬ large c.denote

def reply {c : Cover (Fin m)} {d : Cover (Fin k)} (a : Arrow c d) :=
  Morphism.encode c (reps c) ++
    (Morphism.encode d (reps d) ++ table (transport a))

theorem at_scale (main : GI.CFSG) (x : Request) :
    Nat.card x.c.denote ≤ (Scales.mk x.t).P ^ cost ∧
    Nat.card x.d.denote ≤ (Scales.mk x.t).P ^ cost := by
  let : IsSimpleGroup x.c.denote := x.simple
  let : Group.IsPerfect x.c.denote := x.perfect
  have h := card_bound main x.sectionBound x.useElements
  exact ⟨h,(Nat.card_congr x.a.iso.toEquiv).ge.trans h⟩

theorem power {α : Type} {Γ : Context α} {x : α → ℕ} (h : Num Γ x) (r : ℕ) :
    Num Γ (fun i => x i ^ r) := by
  induction r with
  | zero => exact (Num.const _ 1).congr fun _ => (pow_zero _).symm
  | succ k ih => exact (ih.mul h).congr fun _ => (pow_succ _ _).symm

theorem measured (main : GI.CFSG) :
    Executes Request.t (fun x => x.a.F.input) (fun x => reply x.a) := by
  apply execute
  intro α Γ e w
  unfold expanded header at w
  obtain ⟨hP,h⟩ := readNat w
  have input := (readNat h).2
  have data := Morphism.parse (fun i => (e i).a.F) input
  have r := power hP cost
  have s := read data.source r (fun i => (at_scale main (e i)).1)
  have t := read data.target r (fun i => (at_scale main (e i)).2)
  exact Word.append s (Word.append t (tabulate (fun i => (e i).a) input s t))

/-- The bound concerns only the simple section, regardless of the size
of either kernel. The two lists give a lift of each letter at each end. -/
theorem uniform (main : GI.CFSG) :
    ∃ (p : RAM.Program) (a b : ℕ), ∀ (m k : ℕ) (c : Cover (Fin m)) (d : Cover (Fin k))
      (f : Arrow c d) (t : ℕ) [IsSimpleGroup c.denote] [Group.IsPerfect c.denote],
      EmbedsSym t c.denote → ¬ large c.denote →
      (∀ j, index d (transport f j) = f.F.map (index c j)) ∧
      RunsIn p (header t f.F.input) (reply f)
        (LogSquaredBudget a b (header t f.F.input).length t) := by
  obtain ⟨p,a,b,h⟩ := measured main
  exact ⟨p,a,b,fun m k c d f t s r e v =>
    ⟨transport_eq f,h ⟨m,k,c,d,f,t,s,r,e,v⟩⟩⟩

end Elements

end GI.LogSquared.Alphabet
end
