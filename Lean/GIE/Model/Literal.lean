module

public import GIE.Model.Short

@[expose] public section

/-! # Reading the bound directly on the evaluator

This is the two-order analogue of the observation in the GI library's
Verification.GlobalAudit. Neither the closure threshold nor a decomposition
is supplied to the program. -/

namespace GIE

open GI

def Literal (p : RAM.Program) (a c : ℕ) : Prop :=
  ∀ (n h r s : ℕ) (G : SimpleGraph (Fin r)) (H : SimpleGraph (Fin s))
    (u : Fin r → List (Fin r)) (v : Fin s → List (Fin s)),
    3 ≤ h → r ≤ n → s ≤ n →
    (¬ Nonempty (CliqueSubdivision G h)) → (¬ Nonempty (CliqueSubdivision H h)) →
    (∀ i, (u i).Nodup ∧ ∀ j, j ∈ u i ↔ G.Adj i j) →
    (∀ i, (v i).Nodup ∧ ∀ j, j ∈ v i ↔ H.Adj i j) →
    let w := encodePair u v
    let limit := 2^(a * (Nat.clog 2 (h+2))^2) * (n+2)^c
    ∃ (k : ℕ) (t : RAM.State) (z : GIE.FullReply r s),
      RAM.run limit ⟨[p], ⟨fun i => if i = 0 then w else [], fun _ => false⟩⟩ = some (k,t) ∧
      w.length + k + (t.reg 1).length ≤ limit ∧
      t.reg 1 = (reply r s).put z ∧
      (z.1 = none ↔ ¬ Nonempty (G ≃g H)) ∧
      (∀ e, z.1 = some e → ∀ i j, G.Adj i j ↔ H.Adj (e i) (e j)) ∧
      z.2.1.length ≤ (r+1)^2 ∧
      (∀ g : Equiv.Perm (Fin r), g ∈ Subgroup.closure {f | f ∈ z.2.1} ↔
        ∀ i j, G.Adj i j ↔ G.Adj (g i) (g j)) ∧
      z.2.2.length ≤ (s+1)^2 ∧
      (∀ g : Equiv.Perm (Fin s), g ∈ Subgroup.closure {f | f ∈ z.2.2} ↔
        ∀ i j, H.Adj i j ↔ H.Adj (g i) (g j))

theorem literal_iff {p : RAM.Program} {a c : ℕ} : GIE.FullBound p a c ↔ Literal p a c := by
  constructor
  · intro b n h r s G H u v hh hr hs g l hu hv
    obtain ⟨z,e,k,t,steps,out,cost⟩ := b n h r s G H _ hh hr hs g l ⟨u,v,hu,hv,rfl⟩
    rw [← out] at cost
    exact ⟨k,t,z,steps.run_eq (LogSquaredBudget a c n h) (by omega),cost,out,
      (exact_witness e).1,(exact_witness e).2,e.2.1.1,e.2.1.2,e.2.2⟩
  · rintro b n h r s G H _ hh hr hs g l ⟨u,v,hu,hv,rfl⟩
    obtain ⟨k,t,z,steps,cost,out,miss,hit,gl,gg,hl,hg⟩ := b n h r s G H u v hh hr hs g l hu hv
    have answer : GIE.Correct G H z.1 := by
      cases e : z.1 with
      | none => exact miss.mp e
      | some f => exact hit f e
    exact ⟨z,⟨answer,⟨gl,gg⟩,hl,hg⟩,k,t,RAM.halts_of_run _ steps,out,by rwa [← out]⟩

end GIE
