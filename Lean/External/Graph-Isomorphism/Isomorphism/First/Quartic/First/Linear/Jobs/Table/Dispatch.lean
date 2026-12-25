module

public import Isomorphism.First.Quartic.First.Linear.Jobs.Table.Overflow
public import GIReduce.Table.Fixed.Prefix.Matching

@[expose] public section

/-!
# The sole remaining branch of the generic numbered table routine

The service is reached only if the child degree exceeds the degree
bound and the ordered image list overflows the original cutoff. The
reduction to this subproblem preserves both the literal request log
and the numbered answer.
-/

noncomputable section

namespace GI.Quartic.TableRAM

open GI.RAM GI.RAM.Formula GI.Tables GI.Faithful
open GI.Quartic.OrdinaryRAM.Regular.Layers

variable {k : ℕ} {r : Rates} {M : ∀ d, 5 ≤ d → PrimitiveService r d k}

def ResidualRuns (M : ∀ d, 5 ≤ d → PrimitiveService r d k) : Prop :=
  ∀ {α : Type} {Γ : Context α} (x : α → Session) (hd : ∀ i, 5 ≤ (x i).d)
    (U : ∀ i, PrimitiveService (x i).r (x i).d k),
    (∀ i, (x i).r = r) → (∀ i, HEq (U i) (M (x i).d (hd i))) →
    ∀ z : ∀ i, Focus (x i), Selected Γ x z →
    ∀ (h : ∀ i, ¬ (z i).q ≤ (x i).d) (e : ∀ i, (z i).scan k = none),
    let p := fun i => (z i).remaining (U i) (h i) (e i)
    Ready Γ x p → Executes Γ x p

namespace ResidualRuns

variable (run : ResidualRuns M)

include run

theorem large {α : Type} {Γ : Context α} {x : α → Session}
    (hd : ∀ i, 5 ≤ (x i).d) (U : ∀ i, PrimitiveService (x i).r (x i).d k)
    (rate : ∀ i, (x i).r = r) (actual : ∀ i, HEq (U i) (M (x i).d (hd i)))
    (z : ∀ i, Focus (x i)) (data : Selected Γ x z) (h : ∀ i, ¬ (z i).q ≤ (x i).d)
    (live : Ready Γ x (fun i => (z i).job (hd i) (U i))) :
    Executes Γ x (fun i => (z i).job (hd i) (U i)) := by
  apply Plays.option (z := fun i => (z i).scan k) (data.overflow hd k)
  · intro β f e
    let p := fun i => (z (f i)).remaining (U (f i)) (h (f i)) (e i)
    have eq := fun i => (z (f i)).overflow_requests (hd (f i)) (U (f i)) (h (f i)) (e i)
    have child := (live.reindex f).restrict (fun i => (x (f i)).used (p i)) (by
      intro i w hw
      dsimp only [Session.used]
      rw [eq i]
      exact hw)
    have sent := run (fun i => x (f i)) (fun i => hd (f i)) (fun i => U (f i))
      (fun i => rate (f i)) (fun i => actual (f i)) (fun i => z (f i))
      (data.reindex f) (fun i => h (f i)) e child
    have answer := Plays.finish sent (v := fun i => (x (f i)).reply
      (shrink (x (f i)).R ((p i).run (x (f i)).f))) (by
        intro γ g out
        exact shrinkWord (fun i => (x (f (g i))).R)
          (fun i => (p (g i)).run (x (f (g i))).f) (child.degree.reindex g) out)
    exact Plays.congr answer (fun i => congrArg (List.flatMap (x (f i)).script) (eq i).symm)
      (fun i => ((z (f i)).overflow_value (hd (f i)) (U (f i)) (h (f i)) (e i)).symm)
  intro β f l e
  exact (data.reindex f).enumerated (fun i => hd (f i)) (fun i => U (f i))
    (fun i => h (f i)) l e (live.reindex f)

theorem cells : CellRuns M := by
  intro α Γ x hd U rate actual data b word h j l hj hl p live
  let z : ∀ i, Focus (x i) := fun i => ⟨b i,h i,j i,l i⟩
  have info : Selected Γ x z := ⟨data,word,hj,hl⟩
  apply Plays.ifTest (Fold.isLess data.degree info.arity)
  · intro β f long
    exact large run (fun i => hd (f i)) (fun i => U (f i)) (fun i => rate (f i))
      (fun i => actual (f i)) (fun i => z (f i)) (info.reindex f)
      (fun i => Nat.not_le_of_lt (long i)) (live.reindex f)
  intro β f small
  exact (info.reindex f).short (fun i => hd (f i)) (fun i => U (f i))
    (fun i => Nat.le_of_not_gt (small i)) (live.reindex f)

theorem computes (good : ∀ d hd, (M d hd).Correct) (priced : ∀ d hd, (M d hd).Priced) :
    Computes (fun d hd => (M d hd).reduction ((by decide : 1 ≤ 5).trans hd)) :=
  CellRuns.computes (cells run) good priced

end ResidualRuns

theorem matching {a : ℕ} (r : Rates)
    (aut : ∀ d, 5 ≤ d → Simple.ExceptionalAut.{0} d a)
    (run : ResidualRuns (fun d hd => Fixed.Prefix.service r hd (aut d hd))) :
    Computes (fun d hd => Ordinary.Matching.tables r hd (aut d hd)) :=
  ResidualRuns.computes run (fun d hd => Fixed.Prefix.service_correct r hd (aut d hd))
    (fun d hd => Fixed.Prefix.service_priced r hd (aut d hd))

end GI.Quartic.TableRAM

