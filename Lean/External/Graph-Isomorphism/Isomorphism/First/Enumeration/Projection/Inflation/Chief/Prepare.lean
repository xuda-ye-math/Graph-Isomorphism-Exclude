module

public import Isomorphism.First.Enumeration.Projection.Inflation.Chief.Budget
public import Isomorphism.First.Quartic.Projection.Inflation.Chief.Prepare

@[expose] public section

/-!
# Supplying the order bound at the start of a perfect step

A two-input formula reads the degree and the payload and prepends the
enumeration exponent. Only this exponent is expanded. The formula on
return can read the saved packet through the same assignment lemma.
-/

namespace GI.RAM.QuarticProjection.Inflation.Chief.Recovered

open Formula First

def parameter (x : Case) := Codec.nat.put x.d

def raw (x : Case) := Codec.nat.put (GI.Enumeration.degreeExponent x.d) ++ x.tail

theorem raw_word : Word (pairPorts Case.input parameter) raw := by
  let Γ := pairPorts Case.input parameter
  have hd : Word Γ parameter := Word.input Γ true
  have hn : Num Γ Case.d := hd.headField.congr fun x => by
    simpa only [List.append_nil,parameter] using field_zero x.d []
  have hs := hn.mul (Cap.log_num (hn.add (Num.const Γ 2)))
  exact hs.put.append (hd.append (Word.input Γ false))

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
  have p₁ := (Cap.power_run (GI.Enumeration.degreeExponent x.d) x.tail (s.set 0 (raw x))
    (State.set_here ..) (hc 2 (.inl (by decide))) (hc 3 (.inl (by decide)))
    (hc 4 (.inl (by decide)))).mono (Cap.scale h.scale h.positive (le_max_right b 2))
  rw [State.set_set] at p₁
  refine (p₀.seq p₁).mono ?_
  rw [Nat.add_mul]
  have := Nat.one_le_pow (max b 2) m h.positive
  omega

end GI.RAM.QuarticProjection.Inflation.Chief.Recovered
