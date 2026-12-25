module

public import GIReduce.LogSquared.Positions.TreeDualImageSpaces

@[expose] public section

/-!
# Reassemble all solutions over an arbitrary right transversal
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
open GI.FiniteAlgebra GI.FiniteAlgebra.Transport GI.Service GI.LogSquared.Coordinates
variable {G : Type} [Group G] (S : Set G) (L : Subgroup G)
    (W : G → Set L) (e : ∀ t x, x ∈ W t ↔ x.val*t ∈ S)
    (rs : List G) (hr : Covers L rs)

def shiftAnswer (t : G) (z : Stack.Reply (W t)) :=
  Dispatch.Result.shift L.subtype t z.answer

include e in
theorem shift_iff (t : G) (z : Stack.Reply (W t)) (g : G) :
    g ∈ answers (shiftAnswer L W t z) ↔ g*t⁻¹ ∈ L ∧ g ∈ S := by
  rw [shiftAnswer,Dispatch.Result.shift_exact,z.sound]
  constructor
  · rintro ⟨x,hx,rfl⟩
    rw [mul_inv_cancel_right]
    exact ⟨x.property,(e t x).mp hx⟩
  · rintro ⟨hm,hg⟩
    refine ⟨⟨g*t⁻¹,hm⟩,(e t _).mpr ?_,inv_mul_cancel_right g t⟩
    simpa using hg

variable (u : Query.Saved (shiftAnswer L W) id rs)

def found := u.data.filterMap Prod.snd

include hr e in
theorem found_exact : (⋃ z ∈ found L W rs u, z.solutions) = S := by
  ext g
  rw [Set.mem_iUnion₂]
  constructor
  · rintro ⟨z,hz,hg⟩
    obtain ⟨⟨t,v⟩,hm,rfl⟩ := List.mem_filterMap.mp hz
    obtain ⟨q,hq⟩ := u.valid _ hm
    have ha : g ∈ answers (shiftAnswer L W t q) := by
      rw [show shiftAnswer L W t q = _ from hq]
      exact hg
    exact ((shift_iff S L W e t q g).mp ha).2
  · intro hg
    obtain ⟨t,ht,hk⟩ := hr g
    obtain ⟨q,hq⟩ := u.get ht
    have he := (shift_iff S L W e t q g).mpr ⟨hk,hg⟩
    change (t,shiftAnswer L W t q) ∈ u.data at hq
    cases h : shiftAnswer L W t q with
    | none => rw [h] at he; exact False.elim he
    | some z =>
      rw [h] at hq he
      exact ⟨z,List.mem_filterMap.mpr ⟨(t,some z),hq,rfl⟩,he⟩

end DualAxis
end Passive

end Mixed
end GI.LogSquared.Positions
end

