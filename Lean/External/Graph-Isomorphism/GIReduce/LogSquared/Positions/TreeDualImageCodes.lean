module

public import GIReduce.LogSquared.Positions.TreeDualImageRecode

@[expose] public section

/-!
# Index all direct and affine requests by one family of finite fields
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Passive
namespace DualAxis
open GI.Vector.Source GI.Linear GI.RadicalFree Subgroup
open GI.Abelian.Heavy.Normalizer
open scoped GI.Linear
open Module GI.FiniteAlgebra GI.FiniteAlgebra.Transport GI.Service Function
variable {G H X : Type} [Group G] [Group H] (f : G →* H)
    (p : ℕ) [Fact p.Prime]

abbrev Code := Σ n : ℕ, Cut.Packet (GaloisField p (n+1)) f

def codeReply (i : Code f p) := Stack.Reply (Cut.hit i.2)
def codeCost (i : Code f p) := Cut.packetSize i.2 p

theorem codeCost_pos (i : Code f p) : 0 < codeCost f p i :=
  Cut.packet_pos i.2 p

def sendCode (n : ℕ) (q : Cut.Packet (GaloisField p (n+1)) f) :
    Cut.Plan (codeReply f p) (codeCost f p) (Cut.hit q) (Cut.packetSize q p) :=
  ⟨.ask ⟨n,q⟩ .done,fun _ => le_rfl⟩

variable {F : Type} [Field F] [Finite F] [Algebra (ZMod p) F]

def fieldCode (F : Type) [Field F] [Finite F] [Algebra (ZMod p) F] :
    F ≃ₐ[ZMod p] GaloisField p (finrank (ZMod p) F - 1 + 1) := by
  apply GaloisField.algEquivGaloisField
  rw [Nat.sub_add_cancel (show 1 ≤ finrank (ZMod p) F from finrank_pos)]
  exact (Module.natCard_eq_pow_finrank (K := ZMod p)).trans
    (by rw [Nat.card_eq_fintype_card,ZMod.card])

omit [Finite F] in
theorem packet_charge (q : Cut.Packet F f) :
    Cut.charge (finrank (ZMod p) F) q.x.range = Cut.packetSize q p := by
  rw [Cut.charge,LinearMap.finrank_range_of_inj q.hx,Module.finrank_pi,Module.finrank_pi,
    Fintype.card_fin,Fintype.card_fin]
  rfl

end DualAxis
end Passive

end Mixed
end GI.LogSquared.Positions
end

