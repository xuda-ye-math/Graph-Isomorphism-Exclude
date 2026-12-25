module

public import GIReduce.LogSquared.Positions.TreePassiveRoundRootBridge

@[expose] public section

/-!
# Track the characteristic across both deletion and paired replacement
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Passive
open GI.FiniteAlgebra GI.FiniteAlgebra.Transport Module GI.Service
open GI.Vector.Source Function GI.Abelian.Heavy RadicalFree GI.LogSquared.Models
variable {p : ℕ} [Fact p.Prime] {Y : Type} [Fintype Y] [DecidableEq Y] {z : Limits}
    (v : Instance p Y z)
attribute [local instance] Instance.eqGroup jointDefect_normal

def Panel.inPrime (P : Panel z) (p : ℕ) := ∀ i, CharP (P.L.E i) p

omit [Fact p.Prime] in
theorem keep_prime {P : Panel z} (hp : P.inPrime p) (B : Finset P.I) :
    (P.without B).inPrime p := fun i => hp i.val

omit [Fact p.Prime] in
theorem paired_prime {I : Type} [Fintype I] [DecidableEq I] {T : I → Type}
    [∀ i, Group (T i)] [∀ i, DecidableEq (T i)] {k : ℕ} {w : I → ℕ}
    (D : ∀ i, Paired (T i) p (w i)) (h : ∀ i, (D i).KernelBound k)
    (cap : ∀ i, Nat.clog 2 (Nat.card (D i).position) ≤ z.a)
    (width : ∀ i, w i ≤ z.r) (count : Fintype.card I + 1 ≤ 2^z.r) :
    (pairedPanel D h z cap width count).inPrime p := fun (i : I) => (D i).model.characteristic

omit [DecidableEq Y] in
theorem Instance.finite_source : Finite v.q.H := Finite.of_injective _ v.q.injective

end Passive

end Mixed
end GI.LogSquared.Positions
end

