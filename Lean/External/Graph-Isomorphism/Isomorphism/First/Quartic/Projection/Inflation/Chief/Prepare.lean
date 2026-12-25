module

public import Isomorphism.First.Quartic.Projection.Inflation.Chief.Budget
public import GIMachine.First.Cap.Program

@[expose] public section

/-!
# Supplying the order bound at the start of a perfect step

A two-input formula reads the degree and the payload and prepends the
quadratic exponent. Only this exponent is expanded. The formula on
return can read the saved packet through the same assignment lemma.
-/

namespace GI.RAM.QuarticProjection.Inflation.Chief

open Formula First

def pairPorts {α : Type} (u v : α → Bits) : Context α :=
  ⟨Bool, fun i x => if i then v x else u x⟩

theorem assign {α : Type} {u v w : α → Bits}
    (h : Word (pairPorts u v) w) (k j : ℕ) (hj : 0 < j) (ht : j < 33+k) :
    ∃ (p : Program) (A b : ℕ), ∀ (x : α) (s : State) (m : ℕ),
      s.reg j = v x → Clean k s → (u x).length + 1 ≤ m → (v x).length + 1 ≤ m →
      RunsTo p (s.set 0 (u x)) (s.set 0 (w x)) (A*m^b) := by
  let reg := fun i : Bool => if i then j else 0
  obtain ⟨p,_,⟨A,b,price⟩,run⟩ := Word.assign h reg (dst := 0) (base := 33+k)
    (by rintro (_|_) <;> simp [reg]; omega) (by omega)
  refine ⟨p,A,b,?_⟩
  intro x s m hv hc hu hw
  have r := run (s.set 0 (u x)) x (m-1) (by
    rintro (_|_)
    · exact State.set_here ..
    · exact (s.set_other (by omega : j ≠ 0) _).trans hv)
    (by
      rintro (_|_)
      · change (u x).length ≤ _
        omega
      · change (v x).length ≤ _
        omega)
    (by rw [State.set_here]; omega)
    (fun i hi => (s.set_other (by omega : i ≠ 0) _).trans (hc i (.inr hi)))
  rw [State.set_set] at r
  have hp := price (m-1)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ m)] at hp
  exact r.mono hp

def parameter (x : Case) := Codec.nat.put x.d

def raw (x : Case) := Codec.nat.put (x.d ^ 2) ++ x.input

theorem raw_word : Word (pairPorts Case.input parameter) raw := by
  let Γ := pairPorts Case.input parameter
  have hd : Word Γ parameter := Word.input Γ true
  have hn : Num Γ Case.d := hd.headField.congr fun x => by
    simpa only [List.append_nil,parameter] using field_zero x.d []
  have hs : Num Γ (fun x => x.d ^ 2) := (hn.mul hn).congr fun _ => (pow_two _).symm
  exact hs.put.append (Word.input Γ false)

theorem prepare (k : ℕ) :
    ∃ (p : Program) (A b : ℕ), ∀ (x : Case) (s : State) (e m : ℕ),
      s.reg 26 = parameter x → Clean k s → Room x e m →
      RunsTo p (s.set 0 x.input) (s.set 0 x.expanded) (A*m^b) := by
  obtain ⟨p,A,b,r⟩ := assign raw_word k 26 (by decide) (by omega)
  refine ⟨.seq p Cap.power,A+33,max b 2,?_⟩
  intro x s e m hd hc h
  have p₀ := (r x s m hd hc h.input (by
    rw [parameter,Codec.nat_length]
    exact h.parameter)).mono (Cap.scale le_rfl h.positive (le_max_left b 2))
  have p₁ := (Cap.power_run (x.d^2) x.input (s.set 0 (raw x))
    (State.set_here ..) (hc 2 (.inl (by decide))) (hc 3 (.inl (by decide)))
    (hc 4 (.inl (by decide)))).mono (Cap.scale h.scale h.positive (le_max_right b 2))
  rw [State.set_set] at p₁
  refine (p₀.seq p₁).mono ?_
  rw [Nat.add_mul]
  have := Nat.one_le_pow (max b 2) m h.positive
  omega

end GI.RAM.QuarticProjection.Inflation.Chief
