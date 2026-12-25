module

public import Isomorphism.Recovery.Full
public import Isomorphism.LogSquared.Words

@[expose] public section

/-!
# One program, one pair of exponents, and a complete register readout

The promised bound is never an input field. On the measured side the
interpreter is run with the larger of the two maximum row lengths.
-/

namespace GI

open EnumerationEvaluator

theorem single_exponential_full_joint_of_cfsg (h : GI.CFSG) :
    ∃ (p : RAM.Program) (a b : ℕ),
      (∀ (n d : ℕ) (G H : SimpleGraph (Fin n)) (w : Bits),
        DegreeBound G d → DegreeBound H d → GraphEncoding G H w →
        FullAnswers p G H w (2^(a*d) * (n+2)^b)) ∧
      (∀ (n : ℕ) (G H : SimpleGraph (Fin n)) (r s : Fin n → List (Fin n)),
        (∀ i, (r i).Nodup ∧ ∀ j, j ∈ r i ↔ G.Adj i j) →
        (∀ i, (s i).Nodup ∧ ∀ j, j ∈ s i ↔ H.Adj i j) →
        let w := wire r s
        let d := max (Finset.univ.sup fun i => (r i).length)
                     (Finset.univ.sup fun i => (s i).length)
        let limit := 2^(a*d) * (n+2)^b
        ∃ c final, RAM.run limit
            ⟨[p], ⟨fun i => if i = 0 then w else [],fun _ => false⟩⟩ = some (c,final) ∧
          w.length + c + (final.reg 1).length ≤ limit ∧
          LogSquared.rawReply G H (final.reg 1)) := by
  obtain ⟨p,a,b,solve⟩ := single_exponential_full_of_cfsg h
  refine ⟨p,a,b,solve,?_⟩
  intro n G H r s hr hs
  obtain ⟨hg,hh⟩ := (actualDegree_le_iff hr hs (actualDegree r s)).mp le_rfl
  obtain ⟨z,hz,c,t,run,out,cost⟩ := solve n _ G H (wire r s) hg hh ⟨r,s,hr,hs,wire_eq r s⟩
  rw [← out] at cost
  have le := (Nat.le_add_left c (wire r s).length).trans
    ((Nat.le_add_right _ _).trans cost)
  exact ⟨c,t,run.run_eq _ le,cost,(LogSquared.raw_iff _ _ _).mpr ⟨z,out,hz⟩⟩

end GI
