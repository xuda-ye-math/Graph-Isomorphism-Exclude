module

public import Isomorphism.First.Alternative.Short.Source.Cut
public import Isomorphism.First.Alternative.Ordinary.Compose

@[expose] public section

/-!
# Compiling the first pass

The conversion uses one fixed local program followed by one call per
short request. The FPT charge suffices even at operation exponent
zero, because the first program must physically write any long
request that it emits.
-/

noncomputable section
namespace GI.Graph.FirstPlans.Alternative.Promoted.CutBlock

open GI.RAM GI.Faithful Candidate Candidate.Source

variable {k : ℕ} {B : Family} (C : CutBlock k B) (P : ShortCompiler)

def power := C.b+max 1 C.b*P.b

def factor := C.A*((P.A+2)*(3+C.A)^P.b+1)

def compile (k : ℕ) (body : Block) : Block :=
  body.substitute (shortCompiler.call k)

theorem step_price {i N : ℕ} (pos : 0 < N) (hi : i ≤ N) :
    1+P.A*i^P.b+1 ≤ (P.A+2)*N^P.b := by
  have he := Nat.mul_le_mul_left P.A (Nat.pow_le_pow_left hi P.b)
  have h₁ := Nat.one_le_pow P.b N pos
  rw [Nat.add_mul]
  omega

theorem price {m n N : ℕ} (pos : 0 < N)
    (hn : n ≤ C.A*(volume N)^C.b)
    (hm : m ≤ n*((P.A+2)*(3*volume N+n)^P.b+1)) :
    m ≤ C.factor P*16^(C.power P)*N^(20*C.power P) := by
  have h : m ≤ C.factor P*(volume N)^(C.power P) :=
    substitution_price (volume_pos pos) hn hm
  rw [volume,Nat.mul_pow,← Nat.pow_mul,← Nat.mul_assoc] at h
  exact h

def firstWith : FirstBlock k B where
  code := C.code.substitute (P.call k)
  A := C.factor P*16^(C.power P)
  b := 20*C.power P
  run := by
    intro d hd x hs hp f hf
    let t := B.pick.choose hd x hs
    let g := B.cutAnswers t hs.le f
    let q := B.cutTask hd t
    let N := x.degree+2+d+(B.firstBody hd t hs.le).localCost f
    have hN : 0 < N := by unfold N; omega
    have replies : ∀ z ∈ q.requests g, (z.val.wireReply (g z)).length ≤ N^5 := by
      intro z hz
      exact (B.cut_price hd t hs.le f hf z hz).trans
        (Nat.pow_le_pow_left (Nat.le_add_left _ _) _)
    obtain ⟨n,run,hn⟩ := C.run d hd x hs hp g (N^5) (B.cut_good t hs.le f hf) replies
    have hcost : q.localCost g+(q.requests g).length ≤
        (B.firstBody hd t hs.le).localCost f := B.cut_charge hd t hs.le f
    have ha : x.degree+2+d+q.localCost g+(q.requests g).length+N^5 ≤ volume N := by
      have h := (packet_bound hN).1
      unfold N at *
      omega
    have hi : n ≤ C.A*(volume N)^C.b := hn.trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ha _))
    let log := fun z => (B.convert t hs.le z).requests f
    obtain ⟨m,r,hm⟩ := run.substitute (D := firstChannel k B x f) (sub := P.call k)
      (B := (P.A+2)*(3*volume N+n)^P.b) rfl (witness k d) log (by
        intro z hz w _
        have hu := request_price (B := B) (t := t) (f := g) run
          (by unfold N; omega) replies z hz
        have hv := volume_pos hN
        exact ⟨_,P.step x t hs.le f z w,step_price P (by omega) hu⟩)
    dsimp only
    rw [B.first_form,Query.run_substitute,Query.requests_substitute]
    exact ⟨m,r,C.price P hN hi hm⟩

def first : FirstBlock k B := C.firstWith shortCompiler

theorem first_code : C.first.code = compile k C.code := rfl

end GI.Graph.FirstPlans.Alternative.Promoted.CutBlock
