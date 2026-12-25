module

public import GIReduce.LogSquared.Positions.TreePassiveRoundPartition

@[expose] public section

/-!
# Extract the actual surviving tags and prove the large least-index condition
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

abbrev Survivors (r : ℕ) := {i : Index P // i ∉ discarded P tables b r}

def pickedModel (i : Survivors P tables b r) :
    GI.LogSquared.Models.Answer (tables i.val).rows.length :=
  (screenModel (tables i.val).rows b r).get (by
    have hn := mt (discarded_iff P tables b i.val).mpr i.property
    exact Option.isSome_iff_ne_none.mpr hn)

theorem pickedModel_spec (i : Survivors P tables b r) :
    screenModel (tables i.val).rows b r = some (pickedModel P tables b i) :=
  (Option.some_get _).symm

def pickedWidth (i : Survivors P tables b r) : ℕ :=
  let j := (pickedModel P tables b i).1.val
  j.m * Nat.clog 2 (j.p ^ j.a)

variable (c : CoverFacts)
include main c in
theorem picked_ready (i : Survivors P tables b r) :
    Ready (tables i.val).all (pickedModel P tables b i) :=
  GI.LogSquared.Models.success c main (tables i.val).all
    (picked (pickedModel_spec P tables b i)).2

include main c in
theorem picked_cover (i : Survivors P tables b r) :
    Nonempty (NaturalCover (simpleType P i.val) (pickedModel P tables b i).1.val.p
      (pickedWidth P tables b i)) :=
  (picked_ready P main tables b c i).natural

include main c in
theorem picked_large (hb : 512 ≤ b) (i : Survivors P tables b r) :
    b * Nat.clog 2 (r+2) < pickedWidth P tables b i ∧
      (r+2)^16 < Simple.minIndex (simpleType P i.val) := by
  have hs := (picked (pickedModel_spec P tables b i)).1
  rw [(tables i.val).length] at hs
  obtain ⟨D⟩ := picked_cover P main tables b c i
  exact wide_degree D hb hs

end Passive

end Mixed
end GI.LogSquared.Positions
end

