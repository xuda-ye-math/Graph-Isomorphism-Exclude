module

public import Isomorphism.LogSquared.RelativeRAM.Tuple.Covers

@[expose] public section

/-! # What the selected family guarantees about the actual refinement -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4500
set_option maxHeartbeats 820000
namespace GI.LogSquared.Wide.Wire.RelativeTuplePlay
open GI.LogSquared.Wide.Wire.TuplePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open GI.LogSquared.Models

variable {α : Type} {Γ : Formula.Context α}

open ModelPlay Star.Residual MatchPlay RelativeCosetPlay
open _root_.CFSG.Open GI.Simple.ClassicalBridge
variable {n B E r k : ℕ} (a : Deck) (τ : RightAction a.G (Fin n)) (i : Fin n)

def alternating (u : Format) (k : ℕ) : PolarData u (k+k) :=
  ⟨_,inferInstance,inferInstance,pairEquiv k,StatedSp k u.K,spTable u.table k⟩

def hermitian (u : Format) (k q : ℕ) : PolarData u k :=
  ⟨_,inferInstance,inferInstance,Equiv.refl _,StatedSU k q u.K,suTable u.table k q⟩

def quadratic (u : Format) (A : Matrix (Fin k) (Fin k) u.K) : PolarData u k :=
  ⟨_,inferInstance,inferInstance,Equiv.refl _,matrixOmega (Models.value A),orthogonalTable u.table A⟩

def Identified (C : Star.Refinement τ i B E) (r : ℕ) (d : Presentation)
    (b : Alphabet d) : Prop :=
  ∃ e : Decoded a.all d.table, Matches a τ i d b e.readout r C

def PolarReport (C : Star.Refinement τ i B E) (r : ℕ) {u : Format} (p : PolarData u k) :=
  Identified a τ i C r p.group p.letters

def Report (C : Star.Refinement τ i B E) (r : ℕ) (u : Format) (k q : ℕ) :
    Models.Tag u.K k → Prop
  | .sl => Identified a τ i C r (sl u k) (double u k)
  | .sp => PolarReport a τ i C r (alternating u (k/2))
  | .su => PolarReport a τ i C r (hermitian u k q)
  | .quad A => PolarReport a τ i C r (quadratic u A)

end GI.LogSquared.Wide.Wire.RelativeTuplePlay
end
