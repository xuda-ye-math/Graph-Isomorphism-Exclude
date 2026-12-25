module

public import Isomorphism.First.Quartic.Projection.Inflation.Chief.Prepare
public import Isomorphism.Quartic.Affine.Descent.Routine
public import GIMachine.First.Labels.Transform

@[expose] public section

/-!
# Exposing the quartic work scale to bounded word formulas

Register 26 supplies the degree. First prepend the fourth power of
the degree and then expand the leading field with the unary doubling
program. No assumption on the length of the caller's suffix is used.
-/

namespace GI.RAM.First.Quartic.Inflation.Affine.Induced

open Formula GI.Quartic GI.Quartic.Inflation
open GI.RAM.QuarticProjection.Inflation GI.RAM.QuarticProjection.Inflation.Linear

variable {α : Type} {d N : α → ℕ} {k : ℕ}

theorem padding (i : ℕ) (x : α → Bits) (hd : ∀ a, 5 ≤ d a) (hN : ∀ a, 16 ≤ N a) :
    Flow k d (fun a => capacity (d a) i (N a)) x
      (fun a => Codec.nat.put (workScale (d a)) ++ x a) := by
  let reg := fun a => Codec.nat.put (d a)
  let Γ := Chief.pairPorts x reg
  have hd' : Word Γ reg := Word.input Γ true
  have h : Num Γ d := hd'.headField.congr fun a => by
    simpa only [List.append_nil,reg] using field_zero (d a) []
  let raw := fun a => Codec.nat.put (d a ^ 4) ++ x a
  have pre : Word Γ raw := (Cap.fixed_power h 4).put.append (Word.input Γ false)
  obtain ⟨p,A,b,r⟩ := Chief.assign pre k 26 (by decide) (by omega)
  have hp : Poly (fun n => A*(n+1)^b) := ⟨A,b,fun _ => le_rfl⟩
  have he : Poly (fun n => 32*(n+1)^2) := ⟨32,2,fun _ => le_rfl⟩
  refine ⟨.seq p Cap.power,_,((Poly.const 1).add hp).add he,?_⟩
  intro a n hn hx s hv hs
  have hw := (parameter_le i (hN a)).trans hn
  have hl : d a + 2 ≤ n := (degree_le_request (hd a)).trans ((request_le_work _).trans hw)
  have h₁ := r a s (n+1) hv hs (Nat.succ_le_succ hx)
    (by change (Codec.nat.put (d a)).length + 1 ≤ _; rw [Codec.nat_length]; omega)
  have h₂ := Cap.power_run (d a ^ 4) (x a) (s.set 0 (raw a)) (State.set_here ..)
    (hs 2 (.inl (by decide))) (hs 3 (.inl (by decide))) (hs 4 (.inl (by decide)))
  rw [State.set_set] at h₂
  exact h₁.seq (h₂.mono (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
    (Nat.succ_le_succ hw) _)))

theorem visible_capacity {Γ : Context α} (i : ℕ)
    (hw : Num Γ (fun a => workScale (d a))) (hn : Num Γ N) :
    Num Γ (fun a => capacity (d a) i (N a)) :=
  Cap.fixed_power (hw.mul (Cap.fixed_power hn 26)) (i+5)

end GI.RAM.First.Quartic.Inflation.Affine.Induced
