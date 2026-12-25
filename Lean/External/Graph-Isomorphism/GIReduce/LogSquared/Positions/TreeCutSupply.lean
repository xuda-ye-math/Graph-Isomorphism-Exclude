module

public import GIReduce.LogSquared.Positions.TreeCutSend
public import GIReduce.Algebra.Finite.Subspace.Coordinates

@[expose] public section

/-!
# Supply generators and coordinates, with row-list evaluation of the two subspace bases
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Cut
open Module GI.FiniteAlgebra GI.FiniteAlgebra.Transport GI.Service
open scoped GI.LogSquared.Positions.Mixed.Stack
variable {F K L : Type} [Field F] [Group K] [Group L] {f : K →* L}
variable {G P V : Type} [Group G] [AddCommGroup V] [Module F V]
    [Fintype P] [DecidableEq P] [DecidableEq K]
    (D : Domain K P) (j : G →* K) (hj : Function.Injective j) (s : Passive.Seeds G)
    (U : Blocks.Sections.Cover F F G V) {n r : ℕ} (b : Basis (Fin n) F V)
variable (hs : ∀ g ∈ (f.comp j).ker, ∃ c : Fˣ, ∀ x, U.act g x = (c : F) • x)
    {X Y : Submodule F V} {Q : Type} {R : Q → Type} {fee : Q → ℕ}
    {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) F]
    (send : ∀ q : Packet F f, Plan R fee (hit q) (packetSize q p))

variable [DecidableEq F]

def sendSpaces (X Y : Submodule F V) :
    Plan R fee (labels U X Y) (charge (finrank (ZMod p) F) X) :=
  sendBases D j hj s U b hs send (standardBasis b X) (standardBasis b Y)

theorem send_rows (x y : List V) (hx : rowSpan F x = X) (hy : rowSpan F y = Y) :
    sendSpaces D j hj s U b hs send X Y =
    sendBases D j hj s U b hs send (explicitBasis b X x hx) (explicitBasis b Y y hy) := by
  rw [explicitBasis_eq,explicitBasis_eq]
  rfl

/-- Data carried by the caller at every reachable group and space. -/
abbrev Supply (F K : Type) [Field F] [Group K] :=
  ∀ {H W : Type} [Group H] [Finite H] [AddCommGroup W] [Module F W]
    [FiniteDimensional F W], ∀ i : H →* K, Function.Injective i →
      Passive.Seeds H × IndexedBasis F W

def scalarFrom (z : Supply F K) :
    Scalar f F R fee (finrank (ZMod p) F) := by
  intro H W _ _ _ _ _ i hi T _ h A B
  obtain ⟨u,n,a⟩ := z (W := W) i hi
  exact sendSpaces D i hi u T a h send A B

def presentFrom (z : Supply (ZMod p) K) : Present p K := by
  intro H W _ _ _ _ _ i hi _
  obtain ⟨u,n,a⟩ := z (W := W) i hi
  exact ⟨u,Coordinates.readBasis a⟩

end Cut

end Mixed
end GI.LogSquared.Positions
end

