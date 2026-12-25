module

public import GIE.Parameters.Program

@[expose] public section

/-! # Proposition A.2 with a distinct output for a failed structural check -/

noncomputable section
namespace GIE

open GI GI.LogSquared.Feedback GIE.Parameters GIE.Machine

/-- All admissible choices are tested. The empty word means that the
choice failed, never that a successful comparison found no isomorphism. -/
def ParameterBound (p : RAM.Program) (a c : ℕ) : Prop :=
  ∀ (r s t b k : ℕ) (G : SimpleGraph (Fin r)) (H : SimpleGraph (Fin s)) (x : Bits),
    PairEncoding G H x → Parameters.Range (max r s) t b k →
    let limit := Anchors.budget a c (max r s) t k
    let w := Parameters.encode t b k x
    (Successful G H t b k → GIE.FullAnswers p G H w limit) ∧
    (¬ Successful G H t b k → RAM.RunsIn p w [] limit)

theorem parameter_reply_nonempty {r s : ℕ} (z : GIE.FullReply r s) :
    (reply r s).put z ≠ [] := by
  rcases z with ⟨u,g,h⟩
  cases u <;> simp [reply,Codec.pair,Codec.option]

theorem parameters_of_cfsg (classification : GI.CFSG) :
    ∃ (p : RAM.Program) (a c : ℕ), ParameterBound p a c := by
  obtain ⟨p,a,c,w⟩ := standalone (k := 0) (N := Attempt.size) (d := Attempt.t)
    (x := Attempt.input) (y := Attempt.output) (Attempt.implementation classification)
    (fun q => q.size_bound.1)
  refine ⟨p,a+c,9*c,?_⟩
  rintro r s t b k G H _ ⟨x,y,hx,hy,rfl⟩ v
  let q : Attempt := ⟨⟨r,s,G,H,x,y,hx,hy⟩,t,b,k,v⟩
  have l : LogSquaredBudget a c q.size t ≤ Anchors.budget (a+c) (9*c) (max r s) t k :=
    Anchors.convert a c (Nat.le_add_right ..)
  have e := (w q).mono l
  constructor
  · intro h
    rw [Attempt.output,dite_eq_left (show q.ok from h)] at e
    exact ⟨(q.packet h).output,(q.packet h).correct,e⟩
  · intro h
    rw [Attempt.output,dite_eq_right (show ¬q.ok from h)] at e
    exact e

/-- One successful test also supplies a description of every cross isomorphism. -/
theorem ParameterBound.success {p : RAM.Program} {a c r s t b k : ℕ}
    {G : SimpleGraph (Fin r)} {H : SimpleGraph (Fin s)} {x : Bits}
    (q : ParameterBound p a c) (h : PairEncoding G H x) (e : Successful G H t b k) :
    ∃ z : GIE.FullReply r s, GIE.FullCorrect G H z ∧ Anchors.Describes G H z ∧
      RAM.RunsIn p (Parameters.encode t b k x) ((reply r s).put z)
        (Anchors.budget a c (max r s) t k) := by
  obtain ⟨z,v,w⟩ := (q r s t b k G H x h e.toRange).1 e
  exact ⟨z,v,Anchors.describes v.1 v.2.1,w⟩

/-- The failure flag is exact even if the graphs are nonisomorphic. -/
theorem ParameterBound.failed_iff {p : RAM.Program} {a c r s t b k : ℕ}
    {G : SimpleGraph (Fin r)} {H : SimpleGraph (Fin s)} {x : Bits}
    (q : ParameterBound p a c) (h : PairEncoding G H x)
    (e : Parameters.Range (max r s) t b k) :
    RAM.RunsIn p (Parameters.encode t b k x) [] (Anchors.budget a c (max r s) t k) ↔
      ¬ Successful G H t b k := by
  refine ⟨fun empty ok => ?_,(q r s t b k G H x h e).2⟩
  obtain ⟨z,_,_,run⟩ := q.success h ok
  exact parameter_reply_nonempty z (run.unique empty)

end GIE
