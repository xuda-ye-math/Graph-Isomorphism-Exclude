module

public import GIReduce.LogSquared.Positions.TreePassivePrepare

@[expose] public section

/-!
# Install the constructed kernels, spans and shifts at the common intersection
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Passive
open Subgroup Batch
variable {S I X Y : Type} [Group S] [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] {T : I → Type} [∀ i, Group (T i)]
    (A : Named S I) (ρ : RightAction S Y) (f : ∀ i, S →* T i)

open GI.FiniteAlgebra GI.FiniteAlgebra.Transport Module

open GI.Service
variable [DecidableEq S] [∀ i, Fintype (T i)] [∀ i, DecidableEq (T i)]
    (D : Service.Domain S X) (s : List S) (hs : listGroup s = ⊤)

variable [Fintype I] [DecidableEq I]

variable (h : Labels A ρ.toPerm f)
    {F V C : Type} [Field F] [AddCommGroup V] [Module F V]
    [Ring C] [Algebra F C] [Module Cᵐᵒᵖ V] [IsScalarTower F Cᵐᵒᵖ V]
    (R : Context F S V C) {n : ℕ} (b : Basis (Fin n) F V) [DecidableEq F]

open GI.LogSquared.Coordinates Discrepancy
variable (u : I → ℕ) (hu : ∀ i, Nat.card (T i) ≤ 2^u i)
variable (x y : V)
variable {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) F] {e m : ℕ}
    (field : Basis (Fin e) (ZMod p) F) (a : Basis (Fin m) F C)

variable (M t : ℕ) (meet : ∀ q : Coupling.Pair S, q.Reply)

include hs hu in
def testAt := condition A ρ.toPerm f R x y
    (fun B => corrected A ρ.toPerm f h B R)
    (fun B => sectionAt A ρ f D s hs B h R b u hu x field a)
    (fun B => stepAt A ρ f D s hs B h R b u hu x y field a) t

include hs hu in
def tests := Across.execute (testAt A ρ f D s hs h R b u hu x y field a t)
  (FrameTree.batches u Finset.univ M t) s hs meet D

include hs hu in
theorem tests_trace (g : ∀ B, Stack.Reply (testAt A ρ f D s hs h R b u hu x y field a t B)) :
    (tests A ρ f D s hs h R b u hu x y field a M t meet).requests g =
      FrameTree.batches u Finset.univ M t :=
  Across.requests _ _ _ _ _ _ g

variable [∀ i, Finite (A.E i)] [Finite F] [Module.Finite F V] [Module.Finite F C]
    (main : CFSG) [fv : ∀ i, Fintype (A.V i)] [dv : ∀ i, DecidableEq (A.V i)]
    [fc : ∀ i, Fintype (A.covectors i)] [dc : ∀ i, DecidableEq (A.covectors i)]
    [eq : ∀ c : GeneratorCoset S, DecidableEq (Subgroup (listGroup c.generators))]
    (pick : ∀ c : GeneratorCoset S, GI.Supplement.Chooser
      (join (A.onGroup (listGroup c.generators).subtype)
        (ρ.comap (listGroup c.generators).subtype).toPerm.ker t))

include hs hu main in
def following :=
  dispatch A ρ f R x y (fun B => corrected A ρ.toPerm f h B R)
    (fun B => sectionAt A ρ f D s hs B h R b u hu x field a)
    (fun B => stepAt A ρ f D s hs B h R b u hu x y field a)
    u M t h (fun B => commutes A ρ.toPerm f h B R) a D main pick

end Passive

end Mixed
end GI.LogSquared.Positions
end

