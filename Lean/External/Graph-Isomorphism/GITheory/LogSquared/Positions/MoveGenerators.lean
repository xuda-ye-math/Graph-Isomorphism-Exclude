module

public import GITheory.LogSquared.Positions.MoveSlice

@[expose] public section

/-!
# Charging differences only on generators and a complement
-/

noncomputable section
namespace GI.LogSquared.Positions
open GI.Vector.Source Function Subgroup

namespace Movement
open GI.FiniteAlgebra Module
variable {G E V : Type} [Group G] [Field E] [AddCommGroup V] [Module E V]
    (ρ : LinearRight E G V) (Y : Subgroup G) {U W : Submodule E V}

def images (W : Submodule E V) : List G → Submodule E V
  | [] => ⊥
  | g :: l => W.map (ρ.act g - LinearMap.id) ⊔ images W l

theorem contains {s : List G} {g : G} (hg : g ∈ s) {x : V} (hx : x ∈ W) :
    ρ.act g x - x ∈ images ρ W s := by
  induction s with
  | nil => contradiction
  | cons a l ih =>
    rw [images]
    rcases List.mem_cons.mp hg with rfl|h
    · exact Submodule.mem_sup_left ⟨x,hx,rfl⟩
    exact Submodule.mem_sup_right (ih h)

theorem by_generators {s : List G} (hs : listGroup s = Y) (hw : Preserves ρ Y W)
    {D : Submodule E V} (h : ∀ g ∈ s, ∀ x ∈ W, ρ.act g x - x ∈ D) :
    spanOn ρ Y W ≤ D := by
  apply (span_le ρ Y _).mpr
  subst Y
  intro g hg
  induction hg using Subgroup.closure_induction with
  | mem a ha => exact h a ha
  | one =>
    intro x _
    rw [ρ.act_one,sub_self]
    exact D.zero_mem
  | mul a b ha _ ia ib =>
    intro x hx
    rw [ρ.act_mul]
    simpa only [sub_add_sub_cancel] using D.add_mem (ib _ (hw a ha x hx)) (ia x hx)
  | inv a ha ia =>
    intro x hx
    have he := ia _ (hw _ ((listGroup s).inv_mem ha) x hx)
    rw [← ρ.act_mul,inv_mul_cancel,ρ.act_one] at he
    simpa only [neg_sub] using D.neg_mem he

theorem span_advance {s : List G} (hs : listGroup s = Y) (hw : Preserves ρ Y W)
    {K : Submodule E V} (hk : U ⊔ K = W) :
    spanOn ρ Y W ≤ spanOn ρ Y U ⊔ images ρ K s := by
  apply by_generators ρ Y hs hw
  intro g hg x hx
  rw [← hk] at hx
  obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp hx
  have hy : g ∈ Y := hs ▸ (show g ∈ listGroup s from Subgroup.subset_closure hg)
  rw [map_add,add_sub_add_comm]
  exact Submodule.add_mem_sup (mem_span ρ Y hy ha) (contains ρ hg hb)

variable [FiniteDimensional E V]

theorem images_bound (s : List G) : finrank E (images ρ W s) ≤ s.length * finrank E W := by
  induction s with
  | nil => rw [images,finrank_bot]; exact Nat.zero_le _
  | cons g l ih =>
    rw [images,List.length_cons,add_mul,one_mul]
    have h := (W.map (ρ.act g - LinearMap.id)).finrank_sup_add_finrank_inf_eq (images ρ W l)
    have := Submodule.finrank_map_le (ρ.act g - LinearMap.id) W
    omega

theorem advance {s : List G} (hs : listGroup s = Y) (hw : Preserves ρ Y W) (h : U ≤ W) :
    finrank E (spanOn ρ Y W) ≤
      finrank E (spanOn ρ Y U) + s.length * (finrank E W - finrank E U) := by
  obtain ⟨L,hL⟩ := U.exists_isCompl
  let K := L ⊓ W
  have hk : U ⊔ K = W := by rw [← sup_inf_assoc_of_le L h,hL.sup_eq_top,top_inf_eq]
  have hd : U ⊓ K = ⊥ := by rw [show K = L ⊓ W from rfl, ← inf_assoc,hL.inf_eq_bot,bot_inf_eq]
  have he := U.finrank_sup_add_finrank_inf_eq K
  rw [hk,hd,finrank_bot] at he
  have he' : finrank E W - finrank E U = finrank E K := by omega
  rw [he']
  apply (Submodule.finrank_mono (span_advance ρ Y hs hw hk)).trans
  have hf := (spanOn ρ Y U).finrank_sup_add_finrank_inf_eq (images ρ K s)
  have hi := images_bound ρ (W := K) s
  omega

end Movement

end GI.LogSquared.Positions
end

