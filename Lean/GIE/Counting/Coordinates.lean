module

public import GIE.Counting.Uniform

@[expose] public section

/-! # Counting a fiber by its missing coordinate -/

noncomputable section
namespace GIE.Counting

open Finset
open scoped Classical
variable {I J K : Type} {A : Finset I} {B : Finset J} {C : Finset K}
variable {f : I → J} {g : J → K} {q r s u : I → Prop} {a : I} {b : J} {m : ℕ}

variable [DecidableEq J]

theorem recover (q : I → K) (inj : ∀ u v, f u = f v → q u = q v → u = v)
    (onto : ∀ j k, ∃ i, f i = j ∧ q i = k)
    (h : ∀ i, f i = b → (i ∈ A ↔ q i ∈ C)) :
    (A.filter fun i => f i = b).card = C.card := by
  apply card_bij (fun a _ => q a)
  · intro i t
    obtain ⟨l,r⟩ := mem_filter.mp t
    exact (h _ r).mp l
  · intro i v j r e
    exact inj i j ((mem_filter.mp v).2.trans (mem_filter.mp r).2.symm) e
  · intro k u
    obtain ⟨i,l,r⟩ := onto b k
    exact ⟨i,mem_filter.mpr ⟨(h i l).mpr (r.symm ▸ u),l⟩,r⟩

theorem Uniform.weight (p : Uniform A B f m) (w : J → ℕ) :
    ∑ i ∈ A, w (f i) = (∑ j ∈ B, w j) * m := by
  rw [← sum_fiberwise_of_maps_to p.maps (fun i => w (f i)),sum_mul]
  apply sum_congr rfl
  intro j hj
  rw [sum_congr (g := fun _ => w j) rfl (fun i u => congrArg w (mem_filter.mp u).2),
    sum_const,p.equal j hj,Nat.mul_comm]
  rfl

end GIE.Counting
