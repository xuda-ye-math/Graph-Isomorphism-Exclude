module

public import GIReduce.LogSquared.Positions.BlockVisit

@[expose] public section

/-!
# An equivariant tuple of matrix blocks detects equality of the slice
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
    (ρ : RightAction L X) (x y : I → X)

variable (hs : ∀ g, g ∈ s) (hl : ∀ i, i ∈ l)


open Coupling
variable (hp : Parameters D P π ρ x y) (ks : List L)
    (hk : listGroup ks = π.ker) (hτ : Function.RightInverse τ π)
    (f : ∀ q : Pair L, q.Reply)

variable {Y : Type} [Fintype Y] [DecidableEq Y] [DecidableEq L] (U : GI.Service.Domain L Y)

variable (a : ∀ q, Site D s P l π τ ρ x y q)

variable {W : Type} (action : RightAction L W) (u v : W)

structure Encoding where
  read : W → I → X
  left : read u = x
  right : read v = y
  equivariant : ∀ i g, read (action.act u g) (D.W.act i (π g)) = ρ.act (read u i) g
  carrier : Set W
  source : u ∈ carrier
  target : v ∈ carrier
  stable : ∀ w ∈ carrier, ∀ g, action.act w g ∈ carrier
  separates : Set.InjOn read carrier

variable (e : Encoding D π ρ x y action u v)

omit [DecidableEq L] [DecidableEq I] [∀ i j, DecidableEq (Iso D i j)] in
include e in
theorem hits_encoded : hits D π ρ x y = {g | action.act u g = v} := by
  ext g
  constructor
  · intro h
    apply e.separates (e.stable _ e.source g) e.target
    funext j
    obtain ⟨i,rfl⟩ := (D.W.actEquiv (π g)).surjective j
    rw [RightAction.actEquiv_apply,e.equivariant,e.left,e.right]
    exact h i
  · intro h i
    have h' := e.equivariant i g
    rw [show action.act u g = v from h,e.left,e.right] at h'
    exact h'.symm

include hs hl hp hk hτ e in
def decode : Query (SiteReply D s P l π τ ρ x y a) (Stack.Reply {g | action.act u g = v}) :=
  (visit D s P l π τ ρ x y hs hl hp ks hk hτ f U a).bind fun r =>
    .done ⟨r.answer,r.sound.trans (hits_encoded D π ρ x y action u v e),r.short⟩

variable (service : CyclicCalls D s P l π τ ρ x y a)
    (k : Type) [Field k] [∀ i, Algebra k (D.K i)]

theorem decoded_dims :
    ((decode D s P l π τ ρ x y hs hl hp ks hk hτ f U a action u v e).requests service).map
      (keySize D s P l k) = requestDims D s P l k := by
  simp only [decode,Query.requests_bind,Query.requests,List.append_nil]
  exact visited_dims _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _

end Blocks

end Mixed
end GI.LogSquared.Positions
end

