module

public import GIMachine.First.Cap.Extract
public import GIMachine.First.Scan.Interface

@[expose] public section

/-!
# Staging the search without losing the aligned word

The cap and columns are built in one scratch register. Both the power
computation and the image search run inside the same relocated program.
The search reply is then prepended to the unchanged aligned word.
-/

noncomputable section

namespace GI.RAM.First.Cap

def attach := Program.seq (transfer 1 2) (transfer 2 0)

theorem attach_run (u : State) (v : Bits) (h₁ : u.reg 1 = []) (h₂ : u.reg 2 = []) :
    RunsTo attach (u.set 1 v) (u.set 0 (v ++ u.reg 0)) (10*v.length+3) := by
  have h := (transfer_exec (u.set 1 v) (show 1 ≠ 2 by decide) v (State.set_here ..)).seq
    (transfer_exec _ (show 2 ≠ 0 by decide) v.reverse (by simp [h₂]))
  simp (disch := decide) only [State.set_other,State.set_set,h₂,List.append_nil,
    List.reverse_reverse,List.length_reverse,State.set_eq _ h₁,State.set_eq _ h₂] at h
  exact h.within.mono (by omega)

namespace Host

variable (x : Host) (S : Scan.Routine) (a deg : ℕ)

def offset (deg : ℕ) := 30+(deg+12)

def search :=
  Program.seq (program a (offset deg+30)) (S.program (offset deg+30))

def launch :=
  Program.seq (extract deg).program (relocate 1 (offset deg) (search S a deg))

def route := Program.seq (launch S a deg) attach

def fee := (extract deg).A + coefficient a + S.A (offset deg+30) + 2

def powerBound := max (extract deg).b (max (exponent a) S.b)

def ratio := 11 * fee S a deg + 4

theorem scale_le (hs : 0 < x.data.size) : (Scales.mk x.d).P ≤ x.data.limit a := by
  have he : 0 < x.data.size^(a+1) := Nat.pow_pos hs
  exact (Nat.le_self_pow (by omega : a+1 ≠ 0) _).trans (Nat.le_mul_of_pos_right _ he)

theorem query_fits {N : ℕ} (hn : x.width + 18 + x.data.limit a ≤ N) :
    x.data.query.length + (Scales.mk x.d).P + 1 ≤ N := by
  have hu := x.query_le
  have hv := x.scale_le a (by simp [data])
  omega

theorem dimensions {N : ℕ} (hn : x.width + 18 + x.data.limit a ≤ N) :
    16+x.data.limit a+x.s+x.q+x.raw.stabilizers.length ≤ N := by
  have hu := x.dims_le.trans x.header_le
  unfold width at hn
  omega

theorem launch_run (u : State) (hu : x.ready deg u) (v : Bits)
    (run : ∀ t, low t → high (offset deg+30) t →
      RunsTo (S.program (offset deg+30)) (t.set 0 (x.data.result a)) (t.set 0 v)
        (S.A (offset deg+30)*(16+x.data.limit a+x.s+x.q+x.raw.stabilizers.length)^S.b))
    {N : ℕ} (hn : x.width + 18 + x.data.limit a ≤ N) :
    RunsTo (launch S a deg) u (u.set 1 v) (fee S a deg * N^powerBound S a deg) := by
  have hN : 0 < N := by omega
  have ha := ((extract deg).run x u hu).mono
    (scale (show x.width+1 ≤ N by omega) hN
      (show (extract deg).b ≤ powerBound S a deg from le_max_left _ _))
  have h₀ := hu.2.2.2.2
  have high' : ∀ i, offset deg ≤ i → (u.set 1 x.data.query).reg i = [] := by
    intro i hi
    unfold offset at hi
    rw [State.set_other _ (show i ≠ 1 by omega)]
    exact h₀ i hi
  have hb := relocate_run 1 (offset deg) (search S a deg) x.data.query v
    (1 + coefficient a*N^powerBound S a deg + S.A (offset deg+30)*N^powerBound S a deg)
    (by
      intro t hl hh
      have hhi : high (offset deg+30) (t.set 0 x.data.query) := by
        intro i hi
        rw [State.set_other _ (show i ≠ 0 by omega)]
        exact hh i hi
      have hp := (Cap.run a _ x.data _ hhi (State.set_here ..)
        (hl 2 (by decide)) (hl 3 (by decide)) (hl 4 (by decide)) (x.query_fits a hn)).mono
        (scale le_rfl hN (show exponent a ≤ powerBound S a deg by unfold powerBound; omega))
      rw [State.set_set] at hp
      exact hp.seq ((run t hl hh).mono (scale (x.dimensions a hn) hN
        (show S.b ≤ powerBound S a deg by unfold powerBound; omega))))
    _ (State.set_here ..) high' (by unfold offset; omega)
  rw [State.set_set] at hb
  refine (ha.seq hb).mono ?_
  have hp : 0 < N^powerBound S a deg := Nat.pow_pos hN
  simp only [fee,Nat.add_mul]
  omega

theorem route_run (u : State) (hu : x.ready deg u) (h₂ : u.reg 2 = []) (v : Bits)
    (run : ∀ t, low t → high (offset deg+30) t →
      RunsTo (S.program (offset deg+30)) (t.set 0 (x.data.result a)) (t.set 0 v)
        (S.A (offset deg+30)*(16+x.data.limit a+x.s+x.q+x.raw.stabilizers.length)^S.b))
    {N : ℕ} (hn : x.width + 18 + x.data.limit a ≤ N) :
    RunsTo (route S a deg) u (u.set 0 (v ++ x.raw.encode))
      (ratio S a deg * N^powerBound S a deg) := by
  have hl := x.launch_run S a deg u hu v run hn
  have he := Driver.register_length hl 1
  rw [State.set_here,hu.2.2.2.1,List.length_nil,Nat.zero_add] at he
  have ht := hl.seq (attach_run u v hu.2.2.2.1 h₂)
  rw [hu.1] at ht
  refine ht.mono ?_
  have hp : 0 < N^powerBound S a deg := Nat.pow_pos (by omega)
  rw [ratio,Nat.add_mul,Nat.mul_assoc]
  omega

end Host
end GI.RAM.First.Cap
