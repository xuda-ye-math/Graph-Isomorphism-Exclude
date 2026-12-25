module

public import GIReduce.Vector.Homogeneous.Quartic.System.Local
public import GIReduce.Bound.LogSquared.VectorEntry.Service

@[expose] public section

/-!
# Terminal responses retaining the lifted cyclic subgroup
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.VectorEntry
open GI.Bound GI.Tasks GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
open GI.Vector.Homogeneous GI.FiniteAlgebra.Transport
open Track
universe i
variable {d e p u w v l t work calls : ℕ} {j : Internal d} {R : Frame j} {c : Rules}
    {X : Tariff.Auxiliary.{i}} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {N : GI.Vector.Affine.Frame.{0,0} p P d}

structure TerminalAnswer (R : Frame j) (c : Rules) (l t work calls : ℕ)
    (N : GI.Vector.Affine.Frame.{0,0} p P d) (y : N.VectorPair) where
  body : Dialogue R c l t N.Raw
  valid : ∀ f, Checks f body → y.Good (body.run f)
  localCost : ∀ f, body.localCost f ≤ work
  requests : ∀ f, (body.requests f).length ≤ calls

abbrev TerminalService (R : Frame j) (e : ℕ) (c : Rules) (l t work calls : ℕ) :=
  ∀ {p u w v : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    (N : GI.Vector.Affine.Frame.{0,0} p P d) (A : Relative N u w v),
    ∀ C : Split.Cyclic A.top.ker d u, A.LiftList C →
    N.Bounds (size j e) → GI.Vector.Source.Sourced N.action (size j e) →
    A.roots.length ≤ (size j e)^12 →
    Track.Reaches R e A.profile → ∀ y : N.VectorPair, TerminalAnswer R c l t work calls N y

def TerminalAnswer.action {y : N.VectorPair} (D : TerminalAnswer R c l t work calls N y)
    (z : (Track.family R e X).Node) (go : Track.Respond R e X c l t z)
    (finish : N.Raw → (Track.family R e X).Reply z)
    (sound : ∀ a, y.Good a → (Track.family R e X).Good z (finish a)) :
    Wide.Action go (work) (calls) where
  body := D.body.bind fun a => .done (finish a)
  visits _ := []
  valid f hf _ := by
    unfold Checks at hf
    rw [Query.requests_bind,Query.requests,List.append_nil] at hf
    rw [Query.run_bind,Query.run]
    exact sound _ (D.valid f hf)
  localCost f := by
    rw [Query.localCost_bind,Query.localCost,Nat.add_zero]
    exact D.localCost f
  requests f := by
    rw [Query.requests_bind,Query.requests,List.append_nil]
    exact D.requests f
  balanced _ := (Track.family R e X).terminal z

end GI.LogSquared.Wide.VectorEntry
end
