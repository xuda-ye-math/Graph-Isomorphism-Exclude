module

public import GIReduce.LogSquared.Positions.TreePassiveRoundJoinedRows

@[expose] public section

/-!
# Single-coordinate lifts respect the common quotient even when the axes meet
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Passive
open GI.Service Function Subgroup
variable {I B R Q : Type} [Fintype I] [DecidableEq I] [Group B] [Group R] [Group Q]
    {T : I → Type} [∀ i, Group (T i)] {p : ℕ} {w : I → ℕ}
    (P : ∀ i, Paired (T i) p (w i)) (A : Axial P Q R)
    (φ : B →* Q) (u : List I) (a : ∀ i, List (B × (P i).position)) (r : List (B × R))

theorem joinRows_match
    (ha : ∀ i, ∀ e ∈ a i, φ e.1 = A.link P i e.2)
    (hr : ∀ e ∈ r, φ e.1 = A.radical e.2)
    (x : B × Paired.product P R) (hx : x ∈ joinRows u a r) :
    φ x.1 = A.alpha P x.2 := by
  rcases List.mem_append.mp hx with h | h
  · obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp h
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hi
    change φ e.1 = A.alpha P (Pi.mulSingle i e.2,1)
    rw [Axial.alpha,MonoidHom.noncommCoprod_apply,Axial.combine,
      MonoidHom.noncommPiCoprod_mulSingle,map_one,mul_one]
    exact ha i e he
  · obtain ⟨e,he,rfl⟩ := List.mem_map.mp h
    change φ e.1 = A.alpha P (1,e.2)
    rw [Axial.alpha,MonoidHom.noncommCoprod_apply,map_one,one_mul]
    exact hr e he

end Passive

end Mixed
end GI.LogSquared.Positions
end

