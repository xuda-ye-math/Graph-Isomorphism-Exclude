module

public import GIReduce.Abelian.Types.Normalized

@[expose] public section

/-!
# A single optional, normalized preliminary question

A missing coset ends the dialogue. Otherwise the normalized question
is issued once, and its reply is pulled back through the permutation
chart and the supplied denominator.
-/

namespace GI.Abelian.Types.ChartAnswer

open GI.Abelian.Preliminary GI.FiniteAlgebra.Transport GI.Service

variable {D U Q X : Type*} [Group D] [Group U] [Group Q] {m n : ℕ}
    [Fintype X] [DecidableEq X]
    (π : U →* Q) (φ : U →* Equiv.Perm (Fin n)) (hk : φ.ker ≤ π.ker)
    (w : List U) (hw : listGroup w = ⊤)
    (u : Q →* Equiv.Perm (Fin m)) (hu : Function.Injective u)
    (f : D →* U) (s : List D) (r : List U) (L : Domain D X)
    (v : Option (GeneratorCoset φ.range)) (A : ∀ a : Request φ.range, a.Reply)

def issue : Query (Request.Reply (H := φ.range)) (Option (GeneratorCoset D)) :=
  match v with
  | none => .done none
  | some z =>
    (dialogue π φ hk w hw u hu (chartRequest f φ s z)).bind fun a =>
      .done (a.map (pullCoset (φ.rangeRestrict.comp f) s (r.map φ.rangeRestrict)
        L (chartDomain φ.range)))

theorem issue_run :
    (issue π φ hk w hw u hu f s r L v).run A =
    lift f φ s r L (chartDomain φ.range) v (run π φ hk w hw u hu A) := by
  cases v with
  | none => rfl
  | some z => rw [issue,Query.run_bind]; rfl

theorem issue_requests :
    (issue π φ hk w hw u hu f s r L v).requests A =
    v.toList.flatMap fun z => (dialogue π φ hk w hw u hu (chartRequest f φ s z)).requests A := by
  cases v with
  | none => rfl
  | some z => simp only [issue,Query.requests_bind,Query.requests,List.append_nil,
      Option.toList_some,List.flatMap_cons,List.flatMap_nil]

theorem issue_count :
    ((issue π φ hk w hw u hu f s r L v).requests A).length ≤ 1 := by
  cases v with
  | none => exact Nat.zero_le _
  | some z =>
    rw [issue_requests,Option.toList_some,List.flatMap_cons,List.flatMap_nil,List.append_nil,
      dialogue,Request.single_request]
    exact le_rfl

end GI.Abelian.Types.ChartAnswer
