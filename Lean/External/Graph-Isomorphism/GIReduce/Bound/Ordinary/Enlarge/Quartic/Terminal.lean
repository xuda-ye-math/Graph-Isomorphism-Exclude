module

public import GIReduce.Bound.Ordinary.Enlarge.Quartic.Active
public import GIReduce.Bound.Ordinary.Enlarge.Quartic.Vector
public import GIReduce.Vector.Homogeneous.Quartic.System.Decision

@[expose] public section

/-!
# Terminal homogeneous transports on a permutation cover

The cyclic subgroup is in the denoted kernel. A terminal computation
returns generators on the original cover. Its short dialogue uses no
recursive child, so the full list of issued questions is charged at
this node, including requests following an invalid reply.
-/

noncomputable section

namespace GI.Faithful.Ordinary.Frame.Quartic

open GI.Bound GI.Tasks GI.Vector.Homogeneous

universe i

variable {d e p : ℕ} {j : Internal d} {R : Frame j} {t : Raised.Plan}
    {X : Tariff.Auxiliary.{i}} [Fact p.Prime] {P : Type} [Fintype P]
    {N : GI.Vector.Affine.Frame.{0,0} p P d}

structure TerminalAnswer (R : Frame j) (t : Raised.Plan)
    (N : GI.Vector.Affine.Frame.{0,0} p P d) (y : N.VectorPair) where
  body : R.ShortProgram t.rules N.Raw
  valid : ∀ f, ValidShort f body → y.Good (body.run f)
  localCost : ∀ f, body.localCost f ≤ localWork t.other j
  requests : ∀ f, (body.requests f).length ≤ localCalls t.other j

abbrev TerminalService (R : Frame j) (t : Raised.Plan) (e : ℕ) :=
  ∀ {p u w v : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    (N : GI.Vector.Affine.Frame.{0,0} p P d) (A : Relative N u w v),
    Split.Cyclic A.top.ker d u →
    N.Bounds (vectorSize t j) → A.roots.length ≤ (vectorSize t j)^12 →
    Mixed.Reached R e A.profile → ∀ y : N.VectorPair, TerminalAnswer R t N y

def TerminalAnswer.action {y : N.VectorPair} (D : TerminalAnswer R t N y)
    (z : (Mixed.family R e X).Node) (go : Mixed.Respond R t e X z)
    (finish : N.Raw → (Mixed.family R e X).Reply z)
    (sound : ∀ a, y.Good a → (Mixed.family R e X).Good z (finish a)) :
    Branch.Action go (localWork t.other j) (localCalls t.other j) where
  body := D.body.bind fun a => .done (finish a)
  visits _ := []
  valid f hf _ := by
    unfold ValidShort at hf
    rw [Query.requests_bind,Query.requests,List.append_nil] at hf
    rw [Query.run_bind,Query.run]
    exact sound _ (D.valid f hf)
  localCost f := by
    rw [Query.localCost_bind,Query.localCost,Nat.add_zero]
    exact D.localCost f
  requests f := by
    rw [Query.requests_bind,Query.requests,List.append_nil]
    exact D.requests f
  balanced _ := (Mixed.family R e X).terminal z

end GI.Faithful.Ordinary.Frame.Quartic
