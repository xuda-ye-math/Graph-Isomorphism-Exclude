module

public import GIReduce.LogSquared.Positions.TreePassivePayment

@[expose] public section

/-!
# Translate each kernel problem and restore a union of whole cosets
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Passive
open GI.FiniteAlgebra GI.FiniteAlgebra.Transport Module
variable {F V C S : Type} [Field F] [Group S] [AddCommGroup V] [Module F V]
    [Ring C] [Algebra F C] [Module Cᵐᵒᵖ V] [IsScalarTower F Cᵐᵒᵖ V]
    (R : Context F S V C) {m : ℕ} (a : Basis (Fin m) F C) (x y : V)
    (K : Subgroup S) (rs : List S) (hr : Covers K rs)

def onKernel : Context F K V C where
  action := R.action.comap K.subtype
  one := R.one
  commutes g := R.commutes g.val

abbrev branchReply (t : S) :=
  Stack.Reply (mixedSet (onKernel R K).action C x ((R.move t 1).symm y))

def keep (t : S) (z : branchReply R x y K t) := Dispatch.Result.shift K.subtype t z.answer

theorem keep_iff (t : S) (z : branchReply R x y K t) (g : S) :
    g ∈ answers (keep R x y K t z) ↔ g*t⁻¹ ∈ K ∧ g ∈ mixedSet R.action C x y := by
  rw [keep,Dispatch.Result.shift_exact,z.sound]
  constructor
  · rintro ⟨h,hh,rfl⟩
    rw [mul_inv_cancel_right]
    exact ⟨h.property,(Batch.shifted R x y t 1 h.val).mpr hh⟩
  · rintro ⟨hm,hg⟩
    refine ⟨⟨g*t⁻¹,hm⟩,(Batch.shifted R x y t 1 (g*t⁻¹)).mp ?_,inv_mul_cancel_right g t⟩
    rwa [inv_mul_cancel_right]

variable (r : Query.Saved (keep R x y K) id rs)

def successful := r.data.filterMap Prod.snd

include hr in
theorem successful_eq :
    (⋃ z ∈ successful R x y K rs r, z.solutions) = mixedSet R.action C x y := by
  ext g
  rw [Set.mem_iUnion₂]
  constructor
  · rintro ⟨z,hz,hg⟩
    obtain ⟨⟨t,v⟩,hm,rfl⟩ := List.mem_filterMap.mp hz
    obtain ⟨q,hq⟩ := r.valid _ hm
    have he : g ∈ answers (keep R x y K t q) := by rw [show keep R x y K t q = _ from hq]; exact hg
    exact ((keep_iff _ _ _ _ _ _ _).mp he).2
  · intro hg
    obtain ⟨t,ht,hk⟩ := hr g
    obtain ⟨q,hq⟩ := r.get ht
    have he := (keep_iff R x y K t q g).mpr ⟨hk,hg⟩
    change (t,keep R x y K t q) ∈ r.data at hq
    cases h : keep R x y K t q with
    | none => rw [h] at he; exact False.elim he
    | some z =>
      rw [h] at hq he
      exact ⟨z,List.mem_filterMap.mpr ⟨(t,some z),hq,rfl⟩,he⟩

end Passive

end Mixed
end GI.LogSquared.Positions
end

