module

public import Isomorphism.LogSquared.ModelRAM.Select

@[expose] public section

/-! # Arithmetic for the precise field used by the model scan -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.ModelPlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open GI.RAM.Quartic
open GI.LogSquared.Models

variable {α : Type} {Γ : Formula.Context α}

/-- Keep the selected multiplication distinct from pointwise multiplication. -/
def Format.K (b : Format) : Type := b.V

instance (b : Format) : Field b.K := PowerCode.build b.p b.a
instance (b : Format) : DecidableEq b.K := inferInstanceAs (DecidableEq b.V)
instance (b : Format) : Finite b.K := inferInstanceAs (Finite b.V)

def Format.table (b : Format) : CoverTable b.K := PowerCode.elements b.p b.a

def Format.pack (b : Format) (v : b.K) : Bits :=
  Coeff.finVector (p := b.p) (n := b.a) v

def Scalar (Γ : Formula.Context α) (u : α → Format) (x : ∀ i, (u i).K) :=
  Word Γ (fun i => (u i).pack (x i))

variable {u : α → Format} {x y : ∀ i, (u i).K}

theorem Supply.table (s : Supply Γ u) :
    Archive.Visible Γ (fun i => (u i).pack) (fun i => (u i).table.rows) := s.elements

theorem Supply.null (s : Supply Γ u) : Scalar Γ u (fun _ => 0) := s.zero

theorem Supply.unit (s : Supply Γ u) : Scalar Γ u (fun _ => 1) := s.one

theorem Scalar.value (h : Scalar Γ u x) : Value Γ u x := h

theorem Scalar.add (h : Scalar Γ u x) (k : Scalar Γ u y) (s : Supply Γ u) :
    Scalar Γ u (fun i => x i + y i) := h.value.add k.value s

theorem Scalar.neg (h : Scalar Γ u x) (s : Supply Γ u) :
    Scalar Γ u (fun i => - x i) := h.value.neg s

theorem Scalar.mul (h : Scalar Γ u x) (k : Scalar Γ u y) (s : Supply Γ u) :
    Scalar Γ u (fun i => x i * y i) := h.value.mul k.value s.selected s

theorem Scalar.inv (h : Scalar Γ u x) (s : Supply Γ u) :
    Scalar Γ u (fun i => (x i)⁻¹) := h.value.reciprocal s.selected s

theorem Scalar.eq (h : Scalar Γ u x) (k : Scalar Γ u y) (s : Supply Γ u) :
    Num Γ (fun i => bit (x i = y i)) := h.value.eq k.value s

end GI.LogSquared.Wide.Wire.ModelPlay
end
