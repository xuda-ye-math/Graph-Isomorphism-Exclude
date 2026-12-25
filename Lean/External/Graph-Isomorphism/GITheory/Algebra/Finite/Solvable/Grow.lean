module

public import GITheory.Algebra.Finite.Solvable.Layer

@[expose] public section

/-!
# Enlarging a class-two layer

A noncommuting chief layer in the centralizer has precisely the scalar
subgroup as its center in the cover. Adjoining it preserves this
condition and multiplies the central quotient orders. The index charge
uses only the smaller chief layer in the linear image.
-/

namespace GI.FiniteAlgebra.Solvable.Layer

open Subgroup

variable {G H : Type*} [Group G] [Group H] {f : G →* H} {A E D : Subgroup G}

theorem of_chief [A.Normal] [D.Normal] [Group.IsSolvable G] (hf : Function.Surjective f)
    (hd : ChiefStep A D) (hc : A ≤ commuteWith f D) (hn : ¬ D ≤ commuteWith f D) :
    Layer f A D := by
  have := commuteWith_normal f hf D
  have he := (hd.gap _ inferInstance (le_inf hd.strict.le hc) inf_le_left).resolve_right
    (fun h => hn (h.ge.trans inf_le_right))
  exact ⟨hd.strict.le,hc,by rw [← map_commutator]; exact Subgroup.map_mono (section_abelian hd),he.le⟩

variable (L : Layer f A E) (M : Layer f A D) (h : D ≤ commuteWith f E)
include L M h

theorem meet : E ⊓ D = A :=
  le_antisymm ((le_inf inf_le_left (inf_le_right.trans h)).trans L.exact) (le_inf L.le M.le)

theorem strict (hd : A < D) : E < E ⊔ D := by
  refine lt_of_le_not_ge le_sup_left (fun he => hd.not_ge ?_)
  exact (le_inf (le_sup_right.trans he) le_rfl).trans (L.meet M h).le

theorem order_sup [E.Normal] :
    A.relIndex (E ⊔ D) = A.relIndex E * A.relIndex D := by
  rw [← relIndex_mul_relIndex _ E _ L.le le_sup_left,relIndex_sup_left,
    ← inf_relIndex_right E D,L.meet M h]

theorem join [E.Normal] [(A.map f).Normal] : Layer f A (E ⊔ D) := by
  refine ⟨L.le.trans le_sup_left,commuteWith_sup L.central M.central,?_,?_⟩
  · rw [Subgroup.map_sup]
    exact GI.Linear.Core.sup_commutator L.bracket M.bracket (commuteWith_image h)
  · intro x hx
    obtain ⟨h₁,h₂⟩ := hx
    obtain ⟨a,ha,b,hb,rfl⟩ := mem_sup_of_normal_left.mp h₁
    have ha' : a ∈ commuteWith f E :=
      (commuteWith f E).mul_mem_cancel_right (h hb) |>.mp (commuteWith_le le_sup_left h₂)
    have hb' : b ∈ commuteWith f D :=
      (commuteWith f D).mul_mem_cancel_left (commuteWith_flip h ha) |>.mp
        (commuteWith_le le_sup_right h₂)
    exact A.mul_mem (L.exact ⟨ha,ha'⟩) (M.exact ⟨hb,hb'⟩)

variable [E.Normal] [Finite H] [Group.IsSolvable H] [A.Normal] [D.Normal]
  {R : Type*} [CommRing R] [IsDomain R]

theorem index_join (hf : Function.Surjective f) (φ : A.map f →* R)
    (hi : Function.Injective φ) (hd : ChiefStep A D) (n : ℕ)
    (hc : (commuteWith f E).index ≤ n * (A.relIndex E)^14) :
    (commuteWith f (E ⊔ D)).index ≤ n * (A.relIndex (E ⊔ D))^14 := by
  have := (inferInstance : A.Normal).map f hf
  have := (inferInstance : D.Normal).map f hf
  have he := grow_index M.center_eq φ hi (M.image_chief hd)
    (Subgroup.map_mono (f := f) L.le)
  rw [commuteWith,index_comap_of_surjective _ hf] at hc
  rw [commuteWith,index_comap_of_surjective _ hf,Subgroup.map_sup,L.order_sup M h,mul_pow,
    ← mul_assoc,← M.relIndex]
  exact he.trans (Nat.mul_le_mul_right _ hc)

end GI.FiniteAlgebra.Solvable.Layer
