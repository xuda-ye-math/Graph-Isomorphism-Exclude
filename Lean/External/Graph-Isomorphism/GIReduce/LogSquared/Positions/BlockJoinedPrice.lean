module

public import GIReduce.LogSquared.Positions.BlockJoined

@[expose] public section

/-!
# The squared cost bound for all issued child dimensions in one presented layer
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Blocks
open Discrepancy FrameTree.Levels
variable {F H I : Type} [Field F] [Group H] (D : Centers F H I)
    [DecidableEq I] [∀ i j, DecidableEq (Iso D i j)] (s : List H)
open Sections Module
variable (k : Type) [Field k] [∀ i, Algebra k (D.K i)] (M : ArrayData D)
open GI.FiniteAlgebra GI.FiniteAlgebra.Transport
variable (l : List I) {L X : Type} [Group L] (π : L →* H) (τ : H → L)
    (ρ : RightAction L X) (x y : I → X)

variable (hs : ∀ g, g ∈ s) (hl : ∀ i, i ∈ l)


open Coupling
variable (hp : Parameters D (M.profile k) π ρ x y) (ks : List L)
    (hk : listGroup ks = π.ker) (hτ : Function.RightInverse τ π)
    (f : ∀ q : Pair L, q.Reply)

variable {Y : Type} [Fintype Y] [DecidableEq Y] [DecidableEq L] (U : GI.Service.Domain L Y)

variable (a : ∀ q, Site D s (M.profile k) l π τ ρ x y q)

variable {A Z : Type} [Ring A] [AddCommGroup Z] [Module A Z] [Module k Z]
    [Algebra k A] [IsScalarTower k A Z] [Finite L] [FiniteDimensional k Z]
    (V : Sections.Cover A k L Z) {B R S : Submodule A Z} (hb : V.Stable B)
    (hr : R ⊔ B = ⊤) (ht : S ⊔ B = ⊤) {z : Z} (hgen : R = Submodule.span A {z})
    (hkill : Ring.jacobson A • B = ⊥)
    (e : Encoding D π ρ x y (V.quotient (C := Sections.cut B) (V.stable_cut hb)).spaces
      (Sections.slice B R) (Sections.slice B S))

variable (next : ∀ i, Phases.Answer (SiteReply D s (M.profile k) l π τ ρ x y a)
    (Sections.Cover.Reply (k := k) (G := L) (B := B) (X := R)) i)

theorem actual_price [Fintype I] {b : ℕ} (hp' : Periods H b) (hn : l.Nodup)
    (hem : ∀ i, Embeds (M.left i))
    (coord : (B.map (Sections.cut B).mkQ) ≃ₗ[k] M.carrier) :
    let ds := actual D s k M l π τ ρ x y hs hl hp ks hk hτ f U a V hb hr ht hgen hkill e next
    squares ds ≤ (b+4)*(finrank k B)^2 ∧ ∀ n ∈ ds, n ≤ finrank k Z := by
  have hd : finrank k M.carrier ≤ finrank k B := by
    rw [← coord.finrank_eq]
    change finrank k ((B.map (Sections.cut B).mkQ).restrictScalars k) ≤ _
    rw [Submodule.restrictScalars_map]
    exact Submodule.finrank_map_le _ _
  obtain ⟨h1,h2⟩ := block_price D s l k M hn hl hem hp'
  unfold actual oneLayer
  apply V.grade_price
  · erw [decoded_dims]
    exact h1.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hd 2))
  · erw [decoded_dims]
    exact fun n he => (h2 n he).trans hd

theorem actual_record {E : Type} [Group E] {N : Subgroup E} [N.Normal] (w : Grade F N)
    (hs' : w.semi = schedule D s (M.profile k) l)
    (he : w.affine = height k (Sections.Cover.below B R)) :
    (actual D s k M l π τ ρ x y hs hl hp ks hk hτ f U a V hb hr ht hgen hkill e next).Sublist w.budget := by
  unfold actual oneLayer
  apply V.grade_record _ _ _ _ _ _ _ _ _ w _ he
  erw [decoded_dims,hs',request_dims D s _ l k (fun _ => rfl)]

end Blocks

end Mixed
end GI.LogSquared.Positions
end

