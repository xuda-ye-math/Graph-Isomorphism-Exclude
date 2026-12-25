module

public import GIE.Race.Program
public import GIE.Integration.Parameters

@[expose] public section

/-! # Corollary A.3 on unaugmented adjacency lists, with both groups -/

noncomputable section
namespace GIE

open GI GI.LogSquared.Feedback GIE.Parameters GIE.Machine

/-- The output is quantified before the successful triple. The program
receives neither a triple nor a price cap nor any structural certificate. -/
def RaceBound (p : RAM.Program) (a c : ℕ) : Prop :=
  ∀ (r s : ℕ) (G : SimpleGraph (Fin r)) (H : SimpleGraph (Fin s)) (x : Bits),
    PairEncoding G H x →
    ∃ z : GIE.FullReply r s, GIE.FullCorrect G H z ∧ Anchors.Describes G H z ∧
      ∀ (t b k : ℕ), Successful G H t b k →
        RAM.RunsIn p x ((reply r s).put z) (Anchors.budget a c (max r s) t k)

theorem race_of_cfsg (classification : GI.CFSG) :
    ∃ (p : RAM.Program) (a c : ℕ), RaceBound p a c := by
  obtain ⟨p,a,c,w⟩ := standalone (k := 0) (N := Race.size) (d := Race.price)
    (x := Groups.Input.word) (y := fun u => (Race.chosen u).output)
    (Race.implementation classification) (fun u => (Race.fits u).1)
  refine ⟨p,a+c,9*c,?_⟩
  rintro r s G H _ ⟨x,y,hx,hy,rfl⟩
  let u : Groups.Input := ⟨r,s,G,H,x,y,hx,hy⟩
  let v := (Race.chosen u).packet (Race.success u)
  have run := w u
  rw [Attempt.output,dite_eq_left (Race.success u)] at run
  exact ⟨v.output,v.correct,Anchors.describes v.correct.1 v.correct.2.1,
    fun _ _ _ h => run.mono (Race.convert u a c h)⟩

theorem RaceBound.degree {p : RAM.Program} {a c r s : ℕ} (q : RaceBound p a c)
    {G : SimpleGraph (Fin r)} {H : SimpleGraph (Fin s)} {x : Bits} (h : PairEncoding G H x) :
    GIE.FullAnswers p G H x
      (Anchors.budget a c (max r s) (max 5 (Parameters.degree G H)) 1) := by
  obtain ⟨z,v,_,w⟩ := q r s G H x h
  exact ⟨z,v,w _ _ _ (fallback G H)⟩

/-- The final state and charged instruction cost are fixed before the
triple. Even the evaluator with different fuel limits observes that
single execution. In particular no structural advice is read as input. -/
theorem RaceBound.execution {p : RAM.Program} {a c r s : ℕ} (q : RaceBound p a c)
    {G : SimpleGraph (Fin r)} {H : SimpleGraph (Fin s)} {x : Bits} (h : PairEncoding G H x) :
    ∃ (j : ℕ) (u : RAM.State) (z : GIE.FullReply r s),
      (reply r s).decode (u.reg 1) = some z ∧ GIE.FullCorrect G H z ∧ Anchors.Describes G H z ∧
      ∀ t b k, Successful G H t b k →
        let limit := 2^(a * ((Nat.clog 2 (t+2))^2 + k * Nat.clog 2 (max r s+2))) * (max r s+2)^c
        RAM.run limit ⟨[p],RAM.State.initial x⟩ = some (j,u) ∧
        x.length + j + (u.reg 1).length ≤ limit := by
  obtain ⟨z,e,d,w⟩ := q r s G H x h
  obtain ⟨j,u,v,o,_⟩ := w _ _ _ (fallback G H)
  refine ⟨j,u,z,(reply r s).decode_iff.mpr o,e,d,fun t b k choice => ?_⟩
  obtain ⟨m,y,run,_,price⟩ := w _ _ _ choice
  obtain ⟨rfl,rfl⟩ := v.unique run
  rw [← o] at price
  exact ⟨v.run_eq (Anchors.budget a c (max r s) t k) (by omega),price⟩

end GIE
