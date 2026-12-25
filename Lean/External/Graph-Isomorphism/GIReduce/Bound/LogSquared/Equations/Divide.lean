module

public import GIReduce.Bound.LogSquared.Equations.Pull

@[expose] public section

/-!
# Splitting off the top image and retaining the active local action
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Equations
open GI.Bound GI.Faithful GI.Faithful.Ordinary GI.Tasks
open GI.Faithful.Ordinary.Frame GI.Faithful.Ordinary.Frame.Mixed
open Track
open scoped IsMulCommutative GI.Faithful.Layer.Slice
universe i
variable {d w u a b k m e work calls : ℕ} {j g : Internal d} {c : Rules}
    {R : Frame j} {F : Frame g} {hd : 5 ≤ d} {y : Track.Ticket R e}
    {X : Tariff.Auxiliary.{i}} (go : Respond R e X c w u (Sum.inl y))
    (q : Affine.Raw.Item F hd)

variable (ht : F.Exact)

abbrev Active (k work calls : ℕ) :=
  ∀ q : Affine.Raw.Item F hd, Request q k → ¬ q.task.topOnly F → Result go q work calls

abbrev TopCases (k work calls : ℕ) :=
  ∀ (q : Affine.Raw.Item F hd) (z : Request q k) (ho : q.task.topOnly F),
    cap g hd < 2^F.topLog → OnTop go q z ht ho work calls

def divide (fee : ℕ) (active : Active (F := F) (hd := hd) go k work calls)
    (top : TopCases (hd := hd) go ht k work calls) :
    Remaining go hd F k (fee + (fee + work)) calls := fun q z =>
  if ho : q.task.topOnly F then
    (pull go q z ht ho fee (top q z ho (z.large_top ht ho))).charge fee
  else
    ((active q z ho).price (Nat.le_add_left work fee) le_rfl).charge fee

def below (hs : 2^F.topLog ≤ cap g hd)
    (active : Active (F := F) (hd := hd) go k work calls) :
    Remaining go hd F k work calls :=
  fun q z => active q z (z.active ht hs)


end GI.LogSquared.Wide.Equations
end
