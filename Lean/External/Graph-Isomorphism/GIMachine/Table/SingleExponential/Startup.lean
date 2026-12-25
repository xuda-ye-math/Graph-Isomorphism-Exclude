module

public import GIMachine.Encoding.Unary
public import GIMachine.First.Cap.Program
public import GIMachine.Graph.Rooted.Formula.Field

@[expose] public section

/-!
# Computing a scale from register 26

First compute a unary exponent using a formula on the degree. Then
double a unary counter exactly that many times. The program returns
the original payload unchanged and leaves the result in register two.
The proof charges the counter at its actual final length.
-/

namespace GI.RAM.TableScale

open GI.RAM.Formula

def field : Context ℕ := ⟨Unit,fun _ d => Codec.nat.put d⟩

structure Scale where
  exponent : ℕ → ℕ
  word : Word field (fun d => Codec.nat.put (exponent d))

def Scale.value (c : Scale) (d : ℕ) := 2 ^ (c.exponent d)

def work : Scale where
  exponent := id
  word := Word.input field ()

def request : Scale where
  exponent d := (Scales.mk d).r ^ 2
  word := by
    have hd : Word field (fun d => Codec.nat.put d) := Word.input field ()
    have hn : Num field (fun d => d) := hd.headField.congr fun d => by
      simpa only [List.append_nil] using field_zero d []
    exact (First.Cap.square hn).put

theorem work_value (d : ℕ) : work.value d = (Scales.mk d).W := rfl
theorem request_value (d : ℕ) : request.value d = (Scales.mk d).P := rfl

structure Startup (c : Scale) (k : ℕ) where
  code : Program
  A : ℕ
  b : ℕ
  run : ∀ (d : ℕ) (s : State), s.reg 26 = Codec.nat.put d →
    s.reg 2 = [] → s.reg 3 = [] → s.reg 4 = [] →
    (∀ i, 32+k ≤ i → s.reg i = []) →
    RunsTo code s (s.set 2 (ones (c.value d))) (A*(2+d+c.value d)^b)

private def expand : Program := .seq First.Cap.power (readUnary 0 2)

private theorem expand_run (e : ℕ) (s : State) (h₂ : s.reg 2 = []) (h₃ : s.reg 3 = [])
    (h₄ : s.reg 4 = []) :
    RunsTo expand (s.set 0 (Codec.nat.put e ++ s.reg 0))
      (s.set 2 (ones (2^e))) (1+32*(2^e+1)^2+(4*2^e+3)) := by
  have hp := First.Cap.power_run e (s.reg 0)
    (s.set 0 (Codec.nat.put e ++ s.reg 0)) (State.set_here ..) h₂ h₃ h₄
  rw [State.set_set] at hp
  have hr := readUnary_exec (s.set 0 (Codec.nat.put (2^e) ++ s.reg 0))
    (by decide : 0 ≠ 2) (2^e) (s.reg 0) (State.set_here ..)
  rw [State.set_set,State.set_id,State.set_other _ (by decide : 2 ≠ 0),h₂,
    List.append_nil] at hr
  exact hp.seq hr.within

private theorem cost (A b d m : ℕ) :
    1+A*(d+2)^b+(1+32*(m+1)^2+(4*m+3)) ≤ (A+41)*(2+d+m)^(max b 2) := by
  let v := 2+d+m
  have hv : 0 < v := by unfold v; omega
  have h₀ := First.Cap.scale (A:=A) (show d+2 ≤ v by unfold v; omega) hv (le_max_left b 2)
  have h₁ := First.Cap.scale (A:=32) (show m+1 ≤ v by unfold v; omega) hv (le_max_right b 2)
  have h₂ : m ≤ v^(max b 2) := (show m ≤ v by unfold v; omega).trans
    (Nat.le_self_pow (by omega) _)
  have h₃ : 0 < v^(max b 2) := Nat.pow_pos hv
  change _ ≤ (A+41)*v^(max b 2)
  rw [Nat.add_mul]
  omega

theorem available (c : Scale) (k : ℕ) : Nonempty (Startup c k) := by
  obtain ⟨p,A,b,prep⟩ := c.word.compile (fun _ => 26) 0 (32+k)
    (fun _ => by omega) (by omega) (fun _ => by decide)
  refine ⟨⟨.seq p expand,A+41,max b 2,?_⟩⟩
  intro d s hd h₂ h₃ h₄ high
  have pr := prep s d (d+1) (fun _ => hd) (fun _ => (Codec.nat_length d).le) high
  exact (pr.seq (expand_run (c.exponent d) s h₂ h₃ h₄)).mono (cost A b d _)

noncomputable def startup (c : Scale) (k : ℕ) : Startup c k :=
  Classical.choice (available c k)

end GI.RAM.TableScale
