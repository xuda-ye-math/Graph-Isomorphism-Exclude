module

public import Isomorphism.LogSquared.ModelRAM.Multiply
public import GIMachine.First.Quartic.LabelScheme.Roster

@[expose] public section

/-! # Power-coordinate alphabets in variable register contexts -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.ModelPlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open GI.RAM.Quartic
open GI.LogSquared.Models

variable {α : Type} {Γ : Formula.Context α}

structure Format where
  p : ℕ
  a : ℕ
  prime : Fact p.Prime
  positive : NeZero a

attribute [instance] Format.prime Format.positive

abbrev Format.V (b : Format) := PowerCode.Word b.p b.a

def Format.rows (b : Format) : List b.V := PowerCode.words b.p b.a

def Format.ofTrial {n : ℕ} (j : Trial n) : Format :=
  ⟨j.val.p,j.val.a,⟨j.fits.2.1⟩,⟨Nat.ne_of_gt j.fits.2.2.1⟩⟩

structure Supply (Γ : Formula.Context α) (u : α → Format) : Prop where
  prime : Num Γ (fun i => (u i).p)
  degree : Num Γ (fun i => (u i).a)
  count : Num Γ (fun i => (u i).p ^ (u i).a)

def Value (Γ : Formula.Context α) (u : α → Format) (x : ∀ i, (u i).V) :=
  Word Γ (fun i => Coeff.finVector (x i))

open GI.RAM.First.Quartic.LabelScheme (bit_eq_num bit_forall bit_exists)
open GI.RAM.Quartic.Affine.Radical (vector_word vector_at)

variable {u : α → Format} {x y c : ∀ i, (u i).V}

theorem supply {t : α → ℕ} (n : Num Γ t) (j : ∀ i, Trial (t i))
    (h : Given Γ (fun i => (j i).val)) : Supply Γ (fun i => Format.ofTrial (j i)) :=
  ⟨h.prime,h.exponent,field_size n j h⟩

theorem Supply.rows (s : Supply Γ u) :
    Archive.Visible Γ (fun _ => Coeff.finVector) (fun i => (u i).rows) :=
  vectors s.prime s.degree s.count

theorem Supply.lift (s : Supply Γ u) (k : α → ℕ) :
    Supply (Γ.bindFin k) (fun z => u z.1) :=
  ⟨s.prime.liftFin k,s.degree.liftFin k,s.count.liftFin k⟩

theorem Value.lift (hx : Value Γ u x) (k : α → ℕ) :
    Value (Γ.bindFin k) (fun z => u z.1) (fun z => x z.1) := Word.liftFin hx k

theorem Value.mul (hx : Value Γ u x) (hy : Value Γ u y) (hc : Value Γ u c)
    (s : Supply Γ u) : Value Γ u (fun i => PowerCode.product (c i) (x i) (y i)) :=
  multiply (c := c) (x := x) (y := y) s.prime s.degree hc hx hy

end GI.LogSquared.Wide.Wire.ModelPlay
end
