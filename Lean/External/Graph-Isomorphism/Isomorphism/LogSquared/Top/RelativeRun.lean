module

public import Isomorphism.LogSquared.Top.RelativeCost

@[expose] public section

/-!
# Solving one vector pair via the corrected visible table
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Top.RelativeLeaf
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

open GI.Vector.Homogeneous GI.Vector.Homogeneous.Terminal
open scoped GI.LogSquared.Positions.Mixed.Chart

variable {L : Type} [Group L] {π : N.G →* L} (hb : N.Bounds n)
    (Q : ∀ x : N.VectorPair, Prepared n π x)
    (T : ∀ x : Tables.Input N.G, Visible π x → x.measure (Relative.presentation N) ≤ room n ^ 14 →
      Focused.Match R c w u work calls (Fintype.card P) x)
    (z : ℕ)

def run (x : N.VectorPair) : Dialogue R c w u N.Raw :=
  .charge (z + (Q x).cost) ((T _ (Q x).visible (Q x).small).body.bind fun y =>
    .done ((Q x).finish y))

def provide : Linear N R c w u (z + fee n d + work) calls where
  run := run Q T z
  correct x f hf := by
    unfold Checks at hf
    rw [run,Query.requests,Query.requests_bind,Query.requests,List.append_nil] at hf
    rw [run,Query.run,Query.run_bind,Query.run]
    exact (Q x).correct _ ((T _ (Q x).visible (Q x).small).exact f hf)
  price x f := by
    rw [run,Query.localCost,Query.localCost_bind,Query.localCost,Nat.add_zero,Query.requests,
      Query.requests_bind,Query.requests,List.append_nil]
    have ht := (T _ (Q x).visible (Q x).small).priced f
    exact ⟨Nat.add_le_add (Nat.add_le_add_left (charged hb (Q x)) z) ht.1,ht.2⟩

end GI.LogSquared.Wide.Top.RelativeLeaf
end
