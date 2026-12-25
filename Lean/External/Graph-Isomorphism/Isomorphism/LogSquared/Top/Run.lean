module

public import Isomorphism.LogSquared.Top.Ledger

@[expose] public section

/-!
# Running the refined coordinate table in the original top group
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Top
open GI.Bound GI.Faithful GI.Faithful.Ordinary GI.Tables
open GI.Faithful.Ordinary.Frame GI.Faithful.Ordinary.Frame.Mixed
open Track Equations VectorRoute
open GI.LogSquared.Coordinates GI.LogSquared.Coordinates.Native GI.LogSquared.Models
open GI.Vector.Source GI.Position.Batches
open scoped TensorProduct
attribute [local instance] GI.Vector.Affine.Frame.FourthPower.spaceGroup
  GI.Vector.Affine.Frame.FourthPower.spaceModule
variable {d w u a b k m e work calls s n p t v : ℕ} {j g : Internal d} {c : Rules}
    {R : Frame j} {F : Frame g} {hd : 5 ≤ d} {y : Track.Ticket R e}
    [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {N : GI.Vector.Affine.Frame.{0,0} p P d}

variable (hg : GammaHat d N.G) (Q : ∀ x : N.VectorPair, Prepared j e hg x)
    (A : Equations.Service (N := N) (N.available hg) R c w u (capacity j e) work calls)
    (fee : ℕ)

def run (x : N.VectorPair) : Dialogue R c w u N.Raw :=
  .charge (fee + (Q x).cost) ((A _ (Q x).small).body.bind fun z => .done ((Q x).finish z))

def provide (h : ∀ x, (Q x).cost ≤ m) :
    Linear N R c w u (fee + m + work) calls where
  run := run hg Q A fee
  correct x f hf := by
    unfold Checks at hf
    rw [run,Query.requests,Query.requests_bind,Query.requests,List.append_nil] at hf
    rw [run,Query.run,Query.run_bind,Query.run]
    exact (Q x).correct _ ((A _ (Q x).small).exact f hf)
  price x f := by
    rw [run,Query.localCost,Query.localCost_bind,Query.localCost,Nat.add_zero,Query.requests,
      Query.requests_bind,Query.requests,List.append_nil]
    have ht := (A _ (Q x).small).priced f
    exact ⟨Nat.add_le_add (Nat.add_le_add_left (h x) fee) ht.1,ht.2⟩


end GI.LogSquared.Wide.Top
end
