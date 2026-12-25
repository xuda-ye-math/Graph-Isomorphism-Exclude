module

public import Isomorphism.SingleExponential.Auxiliary.Components.Common.Meet
public import GIReduce.Auxiliary.SingleExponential.Components.Common.Finish
public import Isomorphism.SingleExponential.Auxiliary.Basis.Copies

@[expose] public section

/-!
# Running the common unit test on displayed row spaces

The opposite coefficient algebra acts by ordinary right multiplication.
Only the values of the returned units are serialized.
-/

noncomputable section
set_option autoImplicit false

namespace GI.RAM.Auxiliary.SingleExponential.Components

open GI.Auxiliary.Residue GI.Auxiliary.SingleExponential.Components
open GI.Auxiliary.SingleExponential.Recursion GI.Position.Batches Module

open Formula First First.Image GI.Faithful GI.RAM.Quartic GI.FiniteAlgebra
open Double
open First.Quartic.Inflation BasisRAM

open GI.Auxiliary.SingleExponential.Components GI.RAM.Quartic

namespace CommonRAM

variable {α : Type} {Γ : Context α} {p m n : α → ℕ} [∀ i, Fact (p i).Prime]
    {C : α → Type} [∀ i, Ring (C i)] [∀ i, Algebra (ZMod (p i)) (C i)]
    {b : ∀ i, Basis (Fin (m i)) (ZMod (p i)) (C i)}

open MulOpposite First.Quartic.Inflation.Affine.Mixed

section

variable {p m : ℕ} [Fact p.Prime] {C : Type} [Ring C] [Algebra (ZMod p) C]
    (b : Basis (Fin m) (ZMod p) C) (S T : Submodule (ZMod p) C)

def job : UnitRAM.Job where
  p := p
  A := Cᵐᵒᵖ
  V := C
  m := m
  n := m
  a := b.map (opLinearEquiv (ZMod p))
  b := b
  ρ := Common.post p C
  rs := Common.rows b S
  ts := Common.rows b T

theorem reply : (job b S T).reply = unitCode b (Common.find b S T) := by
  have eq : ∀ (o : Option Cᵐᵒᵖ) (h : ∀ u ∈ o, IsUnit u),
      Elimination.result (axes (b.map (opLinearEquiv (ZMod p)))).tests o =
      unitCode b (o.pmap (p := IsUnit) (fun u hu => withInverse b u.unop hu.unop) h) := by
    rintro (_|u) _
    · rfl
    exact congrArg (List.cons true) (unop_vector b u)
  exact eq (Common.raw b S T) _

end

theorem run (a : Nonunit.Visible Γ b) {S T : ∀ i, Submodule (ZMod (p i)) (C i)}
    (s : Subbasis Γ b S) (t : Subbasis Γ b T) :
    Word Γ (fun i => unitCode (b i) (Common.find (b i) (S i) (T i))) := by
  have data : UnitRAM.Input Γ (fun i => job (b i) (S i) (T i)) := by
    have ha := opposite a
    have hs := rows (b := b) (S := S) s
    have ht := rows (b := b) (S := T) t
    refine ⟨ha,a.size,hs,ht,?_⟩
    intro β Δ e k he u v hu hv
    change ∀ i, (C (e i))ᵐᵒᵖ at u
    exact (a.weaken (Δ := Δ) (e := e) ⟨k,he⟩).mul v (fun i => (u i).unop) hv
      (hu.congr fun i => unop_vector (b (e i)) (u i))
  exact (UnitRAM.serves data).congr fun _ => reply _ _ _

end CommonRAM

end GI.RAM.Auxiliary.SingleExponential.Components
