module

public import Isomorphism.First.Quartic.Projection.Wide.Service
public import Isomorphism.First.Quartic.Projection.Cyclic.Service

@[expose] public section

/-!
# Dispatch at the cyclic index

The two successors receive the unchanged packet with its cap.
The one-bit tag is consumed before either successor is run.
-/

namespace GI.RAM.QuarticProjection.Wide

open GI.Faithful Formula ShortRead.Second

def tag (x : Job) : Bits :=
  decide (x.t.J.cyclicIndex ≤ projectedCap x.d x.N) :: capped x.N x.t

def branch (powers wide : Program) : Program :=
  .branch (.top 0) (.seq (.op (.pop 0)) powers) (.seq (.op (.pop 0)) wide)

theorem increase {a b m n r : ℕ} (hn : 0 < n) (hm : m ≤ n) (hb : b ≤ r) :
    a*m^b ≤ a*n^r :=
  Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left hm _).trans (Nat.pow_le_pow_right hn hb))

variable {k i e : ℕ} {W : ∀ d, 5 ≤ d → WideQuotient d i}

theorem dispatch (P : PowersProgram k e) (L : WideProgram k W)
    (d : ℕ) (hd : 5 ≤ d) (N : ℕ) (t : TopQuestion d) (h : BeyondLayers i N t)
    (s : State) (hs : s.reg 26 = Codec.nat.put d) (hc : Clean k s) :
    let z := ((W d hd).extend e).run N t h
    RunsTo (branch P.code L.code) (s.set 0 (tag ⟨d,N,t⟩)) (s.set 0 (answer t z.1))
      (3+(P.A+L.A)*(projectedCap d N+2+d+z.2)^(max P.b L.b)) := by
  dsimp only [WideQuotient.extend,tag]
  split
  · rename_i hj
    rw [decide_eq_true hj]
    have r := (pop s true _).seq (P.run d hd N t ⟨h.1.1.1,hj⟩ s hs hc)
    refine (RunsTo.choose_yes (p := .seq (.op (.pop 0)) P.code)
      (by simp [Test.eval]) r).mono ?_
    rw [Nat.add_mul]
    rw [show ∀ x : ℕ, 1+(1+1+x) = 3+x by intro; omega]
    exact Nat.add_le_add_left ((increase (by omega) (by omega) (le_max_left _ _)).trans
      (Nat.le_add_right _ _)) _
  · rename_i hj
    rw [decide_eq_false hj]
    have r := (pop s false _).seq (L.run d hd N t ⟨h,lt_of_not_ge hj⟩ s hs hc)
    refine (RunsTo.choose_no (by simp [Test.eval]) r).mono ?_
    rw [Nat.add_mul]
    rw [show ∀ x : ℕ, 1+(1+1+x) = 3+x by intro; omega]
    exact Nat.add_le_add_left ((increase (by omega) (by omega) (le_max_right _ _)).trans
      (Nat.le_add_left _ _)) _

theorem assemble (word : Word input tag) (P : PowersProgram k e) (L : WideProgram k W) :
    Nonempty (UnlistedProgram k (fun d hd => (W d hd).extend e)) := by
  obtain ⟨p,A,b,run⟩ := write k word
  refine ⟨⟨.seq p (branch P.code L.code), 4+A+(P.A+L.A), max b (max P.b L.b), ?_⟩⟩
  intro d hd N t h s hs hc
  have h₁ := run d N t s h.1.1.1 hc
  have h₂ := dispatch P L d hd N t h s hs hc
  let z := ((W d hd).extend e).run N t h
  let n := projectedCap d N+2+d+z.2
  have hp : 0 < n := by unfold n; omega
  refine (h₁.seq h₂).mono ?_
  change 1+A*(projectedCap d N+2+d)^b+(3+(P.A+L.A)*n^(max P.b L.b)) ≤
    (4+A+(P.A+L.A))*n^(max b (max P.b L.b))
  rw [Nat.add_mul (4+A) (P.A+L.A), Nat.add_mul 4 A]
  have hn := Nat.one_le_pow (max b (max P.b L.b)) n hp
  have hu := increase (a := A) hp (show projectedCap d N+2+d ≤ n by unfold n; omega)
    (le_max_left b (max P.b L.b))
  have hv := increase (a := P.A+L.A) hp le_rfl (le_max_right b (max P.b L.b))
  omega

end GI.RAM.QuarticProjection.Wide
