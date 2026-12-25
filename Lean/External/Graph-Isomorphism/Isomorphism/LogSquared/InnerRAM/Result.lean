module

public import Isomorphism.LogSquared.InnerRAM.Trials

@[expose] public section

/-! # Recognizing inner automorphisms and returning a representative -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 4500

namespace GI.LogSquared.InnerRAM

open GI.LogSquared.QuotientChief GI.RAM.First.Atom GI.Tables
open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.First.Labels
open GI.Faithful GI.Vector.Affine GI.FiniteAlgebra GI.Service
open GI.RAM.First.Quartic.Inflation
open GI.Vector.Affine.Frame.Chief GI.RAM.Quartic
open scoped _root_.Classical



namespace Test

variable (T : Test)

def row (x : T.a.X) := T.a.D.points.filterMap (T.attempt x)

def choices := T.a.D.points.flatMap T.row

theorem contains {g : T.a.G} (h : T.solves g) : g ∈ T.choices := by
  obtain ⟨x,hx⟩ := T.moving
  exact List.mem_flatMap.mpr ⟨x,T.a.D.covers x,List.mem_filterMap.mpr
    ⟨T.a.D.ρ.act x g,T.a.D.covers _,T.hit g h x hx⟩⟩

def accepts (g : T.a.G) :=
  decide (∀ i : Fin T.s.length,
    T.change (T.s.get i) = g⁻¹ * T.s.get i * g)

def found := T.choices.find? T.accepts

def result := T.found.getD 1

theorem success {g : T.a.G} (h : T.solves g) :
    ∃ y, T.found = some y := by
  cases eq : T.found with
  | some y => exact ⟨y,rfl⟩
  | none =>
    have b := List.find?_eq_none.mp eq g (T.contains h)
    have t : T.accepts g = true := decide_eq_true (fun _ => h _)
    simp [t] at b

theorem equality (f : T.a.G →* T.a.G) (e : ∀ x, T.change x = f x)
    {y : T.a.G} (hy : T.found = some y) : T.solves y := by
  have h : T.accepts y = true := List.find?_some hy
  have h' := of_decide_eq_true h
  let j := (MulAut.conj y⁻¹).toMonoidHom
  have agree : Set.EqOn f j {x | x ∈ T.s} := by
    intro x hx
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hx
    change f _ = y⁻¹ * _ * (y⁻¹)⁻¹
    rw [inv_inv,← e,h' i]
  intro r
  have eq := MonoidHom.eqOn_closure agree (show r ∈ listGroup T.s by
    rw [T.generated]; exact Subgroup.mem_top _)
  change f r = y⁻¹ * r * (y⁻¹)⁻¹ at eq
  rw [e,eq,inv_inv]

theorem valid {g : T.a.G} (h : T.solves g) : T.solves T.result := by
  obtain ⟨y,e⟩ := T.success h
  rw [result,e]
  exact T.equality (MulAut.conj g⁻¹).toMonoidHom
    (fun x => (h x).trans (by change _ = g⁻¹*x*(g⁻¹)⁻¹; rw [inv_inv])) e

end Test

end GI.LogSquared.InnerRAM
end
