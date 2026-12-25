module

public import GIMachine.Quartic.Aligned.Common.Size
public import GIMachine.Quartic.Aligned.Common.Compile
public import GIMachine.Quartic.Aligned.Common.Decode

@[expose] public section

/-!
# Uniform RAM cost of decoding a paired answer

The bound uses only the dimensions and the compactness of the reply.
The response can be incorrect. In particular the machine works on every
reply in the bounded execution tree of the comparison service.
-/

namespace GI.RAM.Quartic.Aligned.Common

open Formula First First.Image GI.Faithful GI.Faithful.Linked.CommonData GI.Tables

theorem response_length {G : Type} [Group G] {m : ℕ} (ρ : G →* Perm m)
    (w : Answer G) (hw : Compact m w) :
    (response ρ w).length ≤ Payload.listBound m + Payload.permBound m + 1 := by
  cases w with
  | none => exact Nat.succ_le_succ (Nat.zero_le _)
  | some g =>
    change (true :: ((Payload.cosetCodec m).put (g.project ρ))).length ≤ _
    rw [List.length_cons]
    apply Nat.succ_le_succ
    apply Payload.coset_length
    rw [GeneratorCoset.project,List.length_map]
    exact hw _ rfl

theorem cost_bound (m : ℕ) :
    2*(m+1)+1+(2 * Payload.permBound m + 1 +
      (Payload.listBound (m+m) + Payload.permBound (m+m) + 1))+1 ≤ (m+2)^7 := by
  unfold Payload.listBound Payload.permBound
  nlinarith only [Nat.zero_le m,Nat.zero_le (m^2),Nat.zero_le (m^3),Nat.zero_le (m^4),
    Nat.zero_le (m^5),Nat.zero_le (m^6),Nat.zero_le (m^7)]

theorem decode_bound (c : Decoder) (w : Answer c.K)
    (hw : Compact (c.width + c.width) w) :
    (c.decodeInput w).length + 1 ≤ c.base^7 := by
  rw [Decoder.decodeInput,List.length_append,List.length_append,Driver.frame_length,
    Driver.frame_length,Codec.nat_length]
  apply le_trans _ (cost_bound c.width)
  exact Nat.add_le_add_right (Nat.add_le_add_left (Nat.add_le_add
    (Nat.add_le_add_right (Nat.mul_le_mul_left _ (Codec.permutation_length_le _)) _)
    (response_length c.cover w hw)) _) _

theorem program {I : Type*} {u v : I → Bits} {N : I → ℕ} {e : ℕ}
    (h : ∀ {α : Type} {Γ : Context α} (a : α → I),
      Word Γ (fun x => u (a x)) → Word Γ (fun x => v (a x)))
    (B : ∀ a, (u a).length + 1 ≤ (N a)^e) :
    ∃ (P : ℕ → Program) (A b : ℕ), ∀ (k : ℕ) (a : I) (s : State), high k s →
      RunsTo (P k) (s.set 0 (u a)) (s.set 0 (v a)) (A*(N a)^b) := by
  obtain ⟨P,A,b,hP⟩ := compile_family u v h
  refine ⟨P,A,e*b,fun k a s hs => (hP k a s hs).mono ?_⟩
  rw [pow_mul]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (B a) _)

theorem decode_program :
    ∃ (P : ℕ → Program) (A b : ℕ), ∀ (k : ℕ) (c : Decoder) (w : Answer c.K),
      Compact (c.width + c.width) w → ∀ s : State, high k s →
      RunsTo (P k) (s.set 0 (c.decodeInput w)) (s.set 0 (c.decodeOutput w)) (A*c.base^b) := by
  let I := Σ c : Decoder, Answer c.K
  let u := fun i : I => i.1.decodeInput i.2
  let v := fun i : I => i.1.decodeOutput i.2
  obtain ⟨P,A,b,hP⟩ := compile_family u v
    (fun a => decode_word (fun x => (a x).1) (fun x => (a x).2))
  refine ⟨P,A,7*b,fun k c w hw s hs => (hP k ⟨c,w⟩ s hs).mono ?_⟩
  rw [pow_mul]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (decode_bound c w hw) _)

end GI.RAM.Quartic.Aligned.Common
