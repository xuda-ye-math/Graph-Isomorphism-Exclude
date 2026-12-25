module

public import GIMachine.First.Align.Submit
public import GIMachine.First.Align.Service
public import GIMachine.First.Schreier.Solver

@[expose] public section

/-!
# Ordered Schreier transport as a total expression on valid inputs

The output is a literal option packet. The time estimate accounts for
the full list of residuals, including any repeated elements.
-/

noncomputable section

namespace GI.RAM.First.Align

open Formula

def charge (C : CellSolver) (k t : ℕ) := 11 * submitCost C k t t t + 4

theorem charge_poly (C : CellSolver) (k : ℕ) : Poly (charge C k) := by
  have one := Poly.const 1
  have t := Poly.input
  have u := (t.add t).add one
  have v := t.add one
  have base := (((Poly.const 16).add t).add t).add t
  have prep := (one.add (((Poly.const 1800).mul (poly_pow u 4)).mul v)).add
    (((Poly.const 8).mul t).add (Poly.const 7))
  have submitPrice := (one.add (((Poly.const 1500).mul (poly_pow u 2)).mul v)).add
    ((Poly.const (Compiler.fee C k)).mul (poly_pow base (Compiler.exponent C)))
  have tail := (((((Poly.const 4).mul t).add ((Poly.const 2).mul t)).add
    ((Poly.const 2).mul t)).add (((Poly.const 200).mul (poly_pow u 2)).mul v)).add
    (Poly.const 11)
  exact ((Poly.const 11).mul ((one.add prep).add ((one.add submitPrice).add tail))).add
    (Poly.const 4)

theorem within {p x : ℕ} (ps : List (Window.Table p × Window.Table x)) (i j : Fin x)
    (C : CellSolver) (k t : ℕ) (ht : (request ps i j).length ≤ t) (s : State)
    (hl : low s) (hh : high k s) :
    RunsTo (program C k) (s.set 0 (request ps i j)) (s.set 0 (reply ps i j)) (charge C k t) := by
  apply (run ps i j C k s hl hh).mono
  simp only [request,Request.header,List.length_append,Codec.nat_length] at ht
  have hp : p ≤ t := by omega
  have hx : x ≤ t := by omega
  have hm : ps.length ≤ t := by omega
  unfold charge submitCost Entry.price Request.effortStart volume
  gcongr

theorem transport_word {α : Type} {Γ : Context α} {p x : α → ℕ}
    {ps : (a : α) → List (Window.Table (p a) × Window.Table (x a))}
    {i j : (a : α) → Fin (x a)}
    (h : Word Γ (fun a => request (ps a) (i a) (j a))) :
    Word Γ (fun a => reply (ps a) (i a) (j a)) :=
  service (program cellSolver) (charge cellSolver) (charge_poly cellSolver)
    (fun k a => within (ps a) (i a) (j a) cellSolver k) h

end GI.RAM.First.Align
