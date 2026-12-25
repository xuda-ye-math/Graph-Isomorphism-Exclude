module

public import Isomorphism.LogSquared.Recount
public import Isomorphism.LogSquared.Words
public import Isomorphism.Recovery.Joint

@[expose] public section

/-! # A short audit statement for the complete graph output at either price -/

set_option autoImplicit false
namespace GI.LogSquared.Recount
open GI.RAM GI.EnumerationEvaluator

def Receipt (p : Program) (bound : ℕ → ℕ → ℕ) : Prop :=
  ∀ (n : ℕ) (G H : SimpleGraph (Fin n)) (r s : Fin n → List (Fin n)),
    (∀ i, (r i).Nodup ∧ ∀ j, j ∈ r i ↔ G.Adj i j) →
    (∀ i, (s i).Nodup ∧ ∀ j, j ∈ s i ↔ H.Adj i j) →
    let w := wire r s
    let d := max (Finset.univ.sup fun i => (r i).length) (Finset.univ.sup fun i => (s i).length)
    ∃ x final, replay (bound n d) ⟨[p], ⟨fun i => if i = 0 then w else [],fun _ => false⟩⟩ =
        some (x, final) ∧
      w.length + x.ticks + x.reads + x.writes + x.addressBits + (final.reg 1).length ≤ bound n d ∧
      rawReply G H (final.reg 1)

theorem transfer {p : Program} {B : ℕ → ℕ → ℕ}
    (h : ∀ (n : ℕ) (G H : SimpleGraph (Fin n)) (r s : Rows n),
      Presents r G → Presents s H →
      let w := wire r s
      let L := B n (actualDegree r s)
      ∃ c final, run L ⟨[p], State.initial w⟩ = some (c, final) ∧
        w.length + c + (final.reg 1).length ≤ L ∧ rawReply G H (final.reg 1)) :
    Receipt p B := by
  intro n G H r s hr hs
  obtain ⟨c,t,hc,cost,ans⟩ := h n G H r s hr hs
  rw [← sameRun, Option.map_eq_some_iff] at hc
  obtain ⟨⟨x,t'⟩,v,eq⟩ := hc
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
  refine ⟨x,t',v,?_,ans⟩
  change (wire r s).length + x.ticks + x.reads + x.writes + x.addressBits +
    (t'.reg 1).length ≤ B n (actualDegree r s)
  simpa only [Counts.total, Nat.add_assoc] using cost

theorem single (h : GI.CFSG) :
    ∃ p a b, Receipt p (fun n d => 2^(a*d) * (n+2)^b) := by
  obtain ⟨p,a,b,_,eval⟩ := single_exponential_full_joint_of_cfsg h
  exact ⟨p,a,b,transfer eval⟩

theorem squared {p : Program} {a b : ℕ} (h : FullBound p a b) :
    Receipt p (fun n d => 2^(a*(Nat.clog 2 (d+2))^2) * (n+2)^b) :=
  transfer ((pointwise_iff p a b).mp h)

end GI.LogSquared.Recount
