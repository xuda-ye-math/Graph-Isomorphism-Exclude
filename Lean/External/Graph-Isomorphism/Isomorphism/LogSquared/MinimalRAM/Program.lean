module

public import Isomorphism.LogSquared.MinimalRAM.Roster
public import GIMachine.First.Atom.Pointwise.Select

@[expose] public section

/-! # All nonabelian minimal normals in polynomial bit time -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 4500

namespace GI.LogSquared.MinimalRAM

open GI.LogSquared.QuotientChief GI.RAM.First.Atom GI.Tables GI.ChiefStep
open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.First.Labels
open GI.Faithful GI.Vector.Affine GI.FiniteAlgebra GI.Service
open GI.RAM.First.Quartic.Inflation
open GI.Vector.Affine.Frame.Chief GI.RAM.Quartic
open scoped _root_.Classical



open GI.LogSquared.QuotientChief QuotientChief.Dispatch

variable {m : ℕ} (c : Cover (Fin m))

def label (s : List c.group) := (Codec.permutation m).list.put (s.map c.group.subtype)
def answer (l : List (List c.group)) := Codec.nat.put l.length ++ l.flatMap (label c)

variable {α : Type} {Γ : Context α} {n : α → ℕ} {z : ∀ i, Cover (Fin (n i))}

theorem emit (h : Explicit.Wire.Given Γ z) :
    Word Γ (fun i => answer (z i) (roster (z i))) := by
  let l := fun i => List.finRange (length (z i))
  let r := fun i => (l i).length
  have nL : Num Γ r := (QuotientChief.count h).congr (fun _ => List.length_finRange.symm)
  let e : Inclusion Γ (Γ.bindFin r) Sigma.fst := ⟨some,fun _ _ => rfl⟩
  let j := fun a : Σ i, Fin (r i) => (l a.1).get a.2
  have pos : Num (Γ.bindFin r) (fun a => (j a).val) := by
    apply (Num.finIndex Γ r).congr
    intro a
    simp only [j,l,List.get_eq_getElem,List.getElem_finRange,Fin.val_cast]
  let b := fun i (u : Index (z i)) => decide (passes (z i) u)
  let v := fun i (u : Index (z i)) => label (z i) (proposal (z i) u)
  have h0 := QuotientChief.lift h e
  have on : Num (Γ.bindFin r) (fun a => if b a.1 (j a) then 1 else 0) := by
    apply (pass_bit h0 j pos).congr
    intro a
    simp only [b,decide_eq_true_eq]
    rfl
  apply Word.congr (Atom.Pointwise.select (l := l) b v nL on (proposed h0 j pos))
  intro i
  simp only [answer,roster,List.length_map,List.flatMap_map]
  rfl

theorem cost : CoreRAM.Polynomial (fun u : QuotientChief.Task => QuotientChief.input u.2)
    (fun u => answer u.2 (roster u.2)) := by
  apply CoreRAM.polynomial
  intro α Γ e h
  exact emit (QuotientChief.read (z := fun i => (e i).2) h)

/-- One program for arbitrary permutation sections. In a radical-free
section the same output exhausts all minimal normal subgroups. -/
theorem uniform :
    ∃ (p : RAM.Program) (b : ℕ), ∀ (m : ℕ) (c : Cover (Fin m)),
      ∃ l : List (List c.group), Full c l (Nonabelian c) ∧
        (RadicalFree c.denote → Full c l (IsMinimal c)) ∧
        RunsIn p (QuotientChief.input c) (answer c l) (((QuotientChief.input c).length+2)^b) := by
  obtain ⟨p,b,go⟩ := cost
  exact ⟨p,b,fun m c => ⟨_,complete c,radical_free c,go ⟨m,c⟩⟩⟩

end GI.LogSquared.MinimalRAM
end
