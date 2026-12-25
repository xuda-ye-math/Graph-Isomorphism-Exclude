module

public import Isomorphism.First.Caller.Align.Interface
public import GIMachine.Driver.Growth

@[expose] public section

/-!
# Output bound for the aligned cell

The bound follows from the growth of a single RAM register. It holds
for the complete packet or for the data after the successful tag.
-/

namespace GI.Graph.FirstPlans.Frame.Layers.Align

open GI.RAM GI.Tables GI.Faithful

variable {G : Type} [Group G] {n m d s : ℕ}
    {ρ : RightAction G (Fin n)} {σ : RightAction G (Fin m)}
    (A : Align) (R : Numbered d s G) (p : Layer ρ σ) (a b : Fin m) (c : Cells G n)

theorem output_length :
    (alignOutput R p a b c).length ≤ (A.A 0+1) * ((alignInput R p a b c).length+2)^(A.b+1) := by
  let u : State := ⟨fun _ => [],fun _ => false⟩
  have h := Driver.register_length (A.run 0 R p a b c u (fun _ _ => rfl) (fun _ _ => rfl)) 0
  rw [State.set_here,State.set_here] at h
  let N := (alignInput R p a b c).length+2
  apply h.trans
  rw [Nat.add_mul,Nat.one_mul,Nat.add_comm]
  exact Nat.add_le_add
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (Nat.le_succ A.b)))
    ((show (alignInput R p a b c).length ≤ N by unfold N; omega).trans
      (Nat.le_self_pow (by omega) _))

theorem aligned_length {z : GeneratorCoset G} (h : transporter R σ a b = some z) :
    (alignedRaw R p a c z.rep).length ≤
      (A.A 0+1) * ((alignInput R p a b c).length+2)^(A.b+1) := by
  have he := A.output_length R p a b c
  rw [alignOutput,h,List.length_cons] at he
  exact (Nat.le_succ _).trans he

end GI.Graph.FirstPlans.Frame.Layers.Align
