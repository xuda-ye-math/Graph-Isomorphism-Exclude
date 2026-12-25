module

public import GIE.Cores.Route

@[expose] public section

/-! # Paying for the selected rule with an explicit tuple capacity -/

noncomputable section
namespace GIE.Cores

open GI GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image
open GI.RAM.First.Quartic.LabelScheme GI.RAM.First.Labels
open GI.RAM.First.Quartic.Inflation GIE.Arrays GIE.Machine GI.FiniteAlgebra.Transport
open GIE.Wire GIE.Transport GIE.Records GIE.Columns Equiv GI.RAM.Quartic
open GIE.Labels GIE.Closure GIE.Boundary GIE.Pieces

variable {α : Type} {Γ : Context α} {n m : α → ℕ}

variable {b t k : α → ℕ} {A : ∀ i, Piece (n i)}

theorem route_known (h : Piece.Known Γ A) (hb : Num Γ b) (ht : Num Γ t) (hk : Num Γ k)
    (hw : Num Γ (fun i => Anchors.span (n i) (k i))) :
    Cut.Known Γ (fun i => route (A i) (b i) (t i) (k i)) := by
  refine ⟨h,?_⟩
  apply Word.congr ((Truth.num hk (.const _ 0)).word
    (x := fun i => mask (core (A i) (b i) (t i)).core)
    (y := fun i => mask (Selection.core (A i) (t i) (k i)).core)
    (core_known h hb ht).core (Selection.core_known h ht hk hw).core)
  intro i
  by_cases e : k i = 0 <;> simp [route,e,mask]

namespace Request

abbrev Jobs := Positions trials
abbrev tape := Machine.indexed Selection.Request.input trials

theorem routine {R : CoprimeSolver} (h : SubsetProgram 20 R) {d : ℕ} :
    Routine d (fun z : Jobs => z.1.t) tape (fun z => Candidate.word (pools z.1 R z.2)) := by
  let P (z : Jobs) := z.1.k = 0
  refine Routine.branch P ?_ ?_ ?_
  · intro α Γ f w
    exact Truth.num (Selection.Request.read (f := fun i => (f i).1) (readNat w).2).length (.const _ 0)
  · let f (a : Subtype P) : Test.Tests := ⟨a.val.1.toTest,single a.val.1 a.property a.val.2⟩
    refine Routine.congr (((Test.routine (d := d) h).pull f).pre ?_) ?_
    · intro α Γ e w
      obtain ⟨j,v⟩ := readNat w
      exact j.put.append (readNat (readNat v).2).2
    · intro a
      dsimp [Function.comp,f]
      rw [pools,dite_eq_left (show a.val.1.k = 0 from a.property)]
  · let f (a : {z // ¬P z}) : Selection.Request.Tests :=
      ⟨a.val.1,multi a.val.1 a.property a.val.2⟩
    refine Routine.congr (((Selection.Request.routine (d := d) h).pull f).pre ?_) ?_
    · exact fun _ w => w
    · intro a
      dsimp [Function.comp,f]
      rw [pools,dite_eq_right (show a.val.1.k ≠ 0 from a.property)]

end Request

end GIE.Cores
