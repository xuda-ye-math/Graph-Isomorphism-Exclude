module

public import GIReduce.LogSquared.Positions.BlockStageRun
public import GIReduce.LogSquared.Positions.BlockEncoding

@[expose] public section

/-!
# Executing both comparisons on a presented radical grade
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

include hs hl hp hk hτ hr ht hgen hkill e in
def oneLayer :=
  V.runGrade hb hr ht hgen U.member_iff hkill
    (decode D s (M.profile k) l π τ ρ x y hs hl hp ks hk hτ f U a _ _ _ e)

variable (next : ∀ i, Phases.Answer (SiteReply D s (M.profile k) l π τ ρ x y a)
    (Sections.Cover.Reply (k := k) (G := L) (B := B) (X := R)) i)

include hs hl hp hk hτ hr ht hgen hkill in
def actual :=
  ((oneLayer D s k M l π τ ρ x y hs hl hp ks hk hτ f U a V hb hr ht hgen hkill e).requests
    next).map (Sum.elim (keySize D s (M.profile k) l k) Sections.Cover.loadDim)

end Blocks

end Mixed
end GI.LogSquared.Positions
end

