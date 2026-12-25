module

public import GIReduce.LogSquared.Positions.BlockStack

@[expose] public section

/-!
# Concrete cyclic requests on the full preimage with an injective submodule encoding
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Blocks
open Discrepancy FrameTree.Levels
variable {F H I : Type} [Field F] [Group H] (D : Centers F H I)
    [DecidableEq I] [∀ i j, DecidableEq (Iso D i j)] (s : List H)
variable (P : Shape I)
open GI.FiniteAlgebra GI.FiniteAlgebra.Transport
variable (l : List I) {L X : Type} [Group L] (π : L →* H) (τ : H → L)
    (ρ : RightAction L X) (x y : I → X) (hτ : Function.RightInverse τ π)

theorem Twisted.stable_map {K : Type} [Field K] {G : Type} [Group G] {c e : ℕ}
    (T : Twisted K G c e) (g : G) {U : Submodule K (Arrays K c e)} (h : Invariant U) :
    Invariant (U.map (T.act g).toLinearMap) := by
  rintro _ ⟨M,hM,rfl⟩ A
  obtain ⟨B,rfl⟩ := (T.twist g).surjective A
  exact ⟨M*B,h _ hM _,T.transported g M B⟩

structure Site (q : Key D s P l) where
  problem : Comparison (D.K q.val.1) (upstairs D q.val.1 π)
    (P.copies q.val.1) (P.width q.val.1) (P.left q.val.1)
  encode : {U : Submodule (D.K q.val.1)
    (Arrays (D.K q.val.1) (P.copies q.val.1) (P.width q.val.1)) // Invariant U} → X
  injective : Function.Injective encode
  moved : ∀ h : upstairs D q.val.1 π,
    encode ⟨_,problem.T.stable_map h problem.stable⟩ = ρ.act (x q.val.1) h.val
  target : encode ⟨_,problem.stable'⟩ = ρ.act (y q.val.2.1) (τ q.val.2.2)⁻¹

variable (a : ∀ q, Site D s P l π τ ρ x y q)

theorem site_exact (q : Key D s P l) :
    (a q).problem.request = localSet D q.val.1 q.val.2.1 π τ ρ x y q.val.2.2 := by
  rw [Comparison.request_eq]
  ext h
  change (a q).problem.source.map ((a q).problem.T.act h).toLinearMap =
    (a q).problem.target ↔ ρ.act (x q.val.1) h.val = ρ.act (y q.val.2.1) (τ q.val.2.2)⁻¹
  rw [← (a q).moved,← (a q).target]
  rw [(a q).injective.eq_iff,Subtype.ext_iff]

abbrev CyclicCalls := ∀ q, Stack.Reply (a q).problem.request

def fromCyclic (next : CyclicCalls D s P l π τ ρ x y a) : Solve D s P l π τ ρ x y :=
  fun q => ⟨(next q).answer,(next q).sound.trans (site_exact _ _ _ _ _ _ _ _ _ a q),
    (next q).short⟩

end Blocks

end Mixed
end GI.LogSquared.Positions
end

