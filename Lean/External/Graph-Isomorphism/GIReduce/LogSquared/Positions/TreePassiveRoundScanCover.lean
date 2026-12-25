module

public import GIReduce.LogSquared.Positions.TreePassiveRoundSelectedWork

@[expose] public section

/-!
# Read the computed cover from the winning tag and change only its characteristic proof
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Passive
open GI.FiniteAlgebra GI.FiniteAlgebra.Transport Module
open GI.Vector.Source Function GI.Abelian.Heavy RadicalFree
variable {G Q : Type} [Group G] [Group Q] (q : G →* Q) (hq : Surjective q)
    (P : ∀ M : minima Q, Power M) [Fintype (minima Q)]
    (omitSet : Finset (Index P))
open Subgroup

variable {I : Type} [Fintype I] (A : Named G I) (t : ℕ)
    [Finite G] [∀ i, Finite (A.E i)] (main : CFSG)
    (h : Gap A ⊤ t) {r : ℕ} (hw : ∀ i, A.width i ≤ r)

open GI.LogSquared.Models
variable [∀ i, DecidableEq (simpleType P i)] (tables : ∀ i, CoverTable (simpleType P i))
    (b : ℕ)

variable {Z : Type} [Group Z] {U : I → Type} [∀ i, Group (U i)]
    (σ : G →* Z) (f : ∀ i, G →* U i) (data : Labels A σ f)

variable (c : CoverFacts) (hb : 512 ≤ b)
    [Group.IsSolvable q.ker] [Group.IsSolvable σ.range]
    {p : ℕ} [Fact p.Prime] [∀ i, CharP (A.E i) p]

def readSelected (j : Survivors P tables b r) :
    NaturalCover (simpleType P j.val) p (pickedWidth P tables b j) :=
  let M := (picked_ready P main tables b c j).readCover
  let he := picked_characteristic q hq P A main hw tables b σ f data c hb (p := p) j
  { M with characteristic := he ▸ M.characteristic }

omit [Fintype I] in
theorem readSelected_dimension (j : Survivors P tables b r) :
    (readSelected q hq P A main hw tables b σ f data c hb (p := p) j).dimension =
      (pickedModel P tables b j).1.val.m := rfl

omit [Fintype I] in
theorem readSelected_field (j : Survivors P tables b r) :
    Nat.card (readSelected q hq P A main hw tables b σ f data c hb (p := p) j).field =
      (pickedModel P tables b j).1.val.p ^ (pickedModel P tables b j).1.val.a := by
  let a := pickedModel P tables b j
  have : Fact a.1.val.p.Prime := ⟨a.1.fits.2.1⟩
  exact PowerCode.size a.1.val.p a.1.val.a

end Passive

end Mixed
end GI.LogSquared.Positions
end

