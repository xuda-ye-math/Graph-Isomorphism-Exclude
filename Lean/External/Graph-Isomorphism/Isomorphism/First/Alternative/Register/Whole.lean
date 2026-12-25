module

public import Isomorphism.First.Alternative.Register.Prefix

@[expose] public section

/-!
# Direct construction on the original internal payload

The payload already contains the two lists needed by the trivial top.
No partition, framed list, degree parameter or auxiliary certificate
is required. The preserving variant retains the original payload for
subsequent intersection steps.
-/

namespace GI.RAM.FrameTable.Single

open GI.Faithful GI.Faithful.Ordinary

variable {d : ℕ} (j : Internal d)

def cosets : Bits :=
  ((Payload.cosetCodec j.degree).pair (Payload.cosetCodec j.degree)).put j.payload.data.2.2

theorem payload : j.payload.encode = input j.degree (roots (whole j)) (relations j) (cosets j) := by
  rw [input,packet,List.append_assoc]
  rfl

theorem consumes (s : State) (hs : free s) (hi : s.reg 0 = j.payload.encode) :
    RunsTo program s ((s.set 0 (cosets j)).set 1 (installedVector (whole j)))
      (4200*j.payload.encode.length^3) := by
  rw [payload] at hi ⊢
  exact run (whole j).owner _ _ (lookupList (whole j))
    (represents _ (whole_pointwise j) (0 : Fin 1)) s hs (cosets j) hi

theorem vector_size : (installedVector (whole j)).length ≤ 5*j.payload.encode.length^3 := by
  let N := j.payload.encode.length
  let l : Fin 1 → List (Window.Table j.degree × Window.Table j.degree) := lookupList (whole j)
  have hn : j.degree+1 ≤ N := by
    simp only [N,payload,input,List.length_append,Codec.nat_length]
    omega
  have hl : (l 0).length ≤ N := by
    have hm : Represents (whole j).owner (0 : Fin 1) (roots (whole j)) (relations j) (l 0) :=
      represents _ (whole_pointwise j) _
    obtain ⟨xs,ys,hx,hy,he⟩ := hm
    rw [he,List.length_append,← hx.length_eq,← hy.length_eq]
    have hc := count_le (roots (whole j)) (relations j) (cosets j)
    simp only [N,payload,input]
    rw [List.length_append]
    exact hc.trans (Nat.le_add_left _ _)
  change (vector l).length ≤ 5*N^3
  rw [singleton]
  change (Codec.nat.put (l 0).length ++ output (l 0)).length + 2 ≤ 5*N^3
  rw [List.length_append,Codec.nat_length]
  have ho := output_length (l 0)
  have ht := Nat.mul_le_mul (Nat.pow_le_pow_left hn 2) hl
  rw [← Nat.pow_succ] at ht
  change _ ≤ N^3 at ht
  rw [Nat.mul_assoc] at ho
  have hN : 3 ≤ N := by
    simp only [N,payload,input,packet,Codec.list,List.length_append,Codec.nat_length]
    omega
  have hu := Nat.le_self_pow (by decide : 3 ≠ 0) N
  omega

theorem external :
    RunsIn program j.payload.encode (installedVector (whole j))
      (4206*j.payload.encode.length^3) := by
  have hs : free (State.initial j.payload.encode) :=
    fun i hi _ => by simp [State.initial,show i ≠ 0 by omega]
  exact (consumes j _ hs rfl).application (State.set_here ..)
    (by have := vector_size j
        have := Nat.le_self_pow (by decide : 3 ≠ 0) j.payload.encode.length
        omega)

def recover := Program.seq (clear 0) (.seq (transfer 15 4) (transfer 4 0))

theorem recover_run (s : State) (w : Bits) (h₄ : s.reg 4 = []) (h₁₅ : s.reg 15 = []) :
    RunsTo recover ((s.set 15 (s.reg 0)).set 0 w) s
      (2*w.length + 10*(s.reg 0).length+5) := by
  have he := clear_exec ((s.set 15 (s.reg 0)).set 0 w) 0 w (State.set_here ..)
  rw [State.set_set] at he
  have ht := transfer_exec ((s.set 15 (s.reg 0)).set 0 []) (show 15 ≠ 4 by decide) (s.reg 0) rfl
  rw [show ((s.set 15 (s.reg 0)).set 0 []).reg 4 = [] from h₄,List.append_nil] at ht
  have hc := he.seq (ht.seq (transfer_exec _ (show 4 ≠ 0 by decide) _ (State.set_here ..)))
  simp (disch := decide) only [Window.set_order,State.set_set,State.set_here,State.set_other,
    List.reverse_reverse,List.length_reverse,List.append_nil] at hc
  rw [State.swap_set _ (show 15 ≠ 0 by decide), State.swap_set _ (show 4 ≠ 0 by decide),
    State.set_set,State.set_id, State.set_eq _ h₄, State.set_eq _ h₁₅] at hc
  rw [State.swap_set _ (show 15 ≠ 0 by decide)]
  apply hc.within.mono
  omega

def preserving := Program.seq (copy 0 15 4) (.seq program recover)

theorem preserves (s : State) (hs : free s) (h₁₅ : s.reg 15 = []) (hi : s.reg 0 = j.payload.encode) :
    RunsTo preserving s (s.set 1 (installedVector (whole j))) (4250*j.payload.encode.length^3) := by
  have hc := copy_exec s (show 0 ≠ 15 by decide) (show 0 ≠ 4 by decide) (by decide)
    (hs 4 (by decide) (by decide))
  rw [h₁₅,List.append_nil] at hc
  have ht : free (s.set 15 (s.reg 0)) := by
    intro i hi hj
    rw [State.set_other _ (show i ≠ 15 by omega)]
    exact hs i hi hj
  have hr := consumes j _ ht hi
  rw [State.swap_set _ (show 0 ≠ 1 by decide),State.swap_set _ (show 15 ≠ 1 by decide)] at hr
  have hf := recover_run (s.set 1 (installedVector (whole j))) (cosets j)
    (hs 4 (by decide) (by decide)) h₁₅
  rw [State.set_other _ (show 0 ≠ 1 by decide)] at hf
  have he := hc.within.seq (hr.seq hf)
  rw [hi] at he
  have hu := Nat.le_self_pow (by decide : 3 ≠ 0) j.payload.encode.length
  have hl : (cosets j).length + 1 ≤ j.payload.encode.length := by
    simp only [payload,input,List.length_append,Codec.nat_length]
    omega
  exact he.mono (by omega)

end GI.RAM.FrameTable.Single
