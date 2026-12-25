module

public import Isomorphism.First.Enumeration.Large.Stack
public import Isomorphism.First.Quartic.Large.Combine

@[expose] public section

/-!
# Assembling the two-pass source above the smaller threshold

The partitioner already accepts every degree exceeding the small
request scale. The first block only needs the nontriviality of its
terminal split. The second block consumes the original compact record.
-/

noncomputable section

namespace GI.Enumeration.Large

open GI.RAM
open GI.Quartic (First Proposal Replies)
open GI.Quartic.Large (Responses FirstPlan SecondPlan SecondBlock
  firstChannel channel partition blocks substitution_fee)
open GI.Graph.FirstPlans.Alternative.Candidate (buffer)
open GI.Graph.FirstPlans.Alternative.Candidate.Source (Eval live live_clean)
open GI.Graph.FirstPlans.Alternative.Promoted
  (prefixSelector witness live_spare pairCode substitution_price sum_bound)

structure FirstBlock (k : ℕ) {p : Faithful.Parameters} (T : FirstPlan p) where
  code : Block
  A : ℕ
  b : ℕ
  run : ∀ d (hd : 5 ≤ d) (x : Faithful.Input d) (hs : 1 < x.degree),
    ∀ f : Responses p x,
    (∀ j : First p x, j.val.Good (f j)) →
    let t := prefixSelector.choose hd x hs
    let q := T d hd x hs
    ∃ n, Eval (firstChannel k x f) code (live x.degree (FrameTable.Promotion.output t))
      (live x.degree (t.promote.encodeReply (q.run f))) (q.requests f) n ∧
      n ≤ A*(x.degree+2+d+q.localCost f)^b

variable {k d : ℕ} {p : Faithful.Parameters} {T : FirstPlan p} {U : SecondPlan p}

/-- Keep the charge for the conversion in the local price. -/
def ordinary (T : FirstPlan p) (U : SecondPlan p) (e d : ℕ) (hd : 5 ≤ d) :
    Expansion p d where
  expand x hs _ :=
    let t := prefixSelector.choose hd x hs
    (Query.charge (t.conversionFee e)
      ((T d hd x hs).bind (fun a => .done (t.recover a)))).substitute (U d hd x)

private theorem finish {Q R α β : Type} {r : Q → Type} {u : R → Type}
    (base : Query r α) (sub : ∀ z, Query u (r z)) (f : α → β) (fee : ℕ) (g : ∀ j, u j) :
    let q := (Query.charge fee (base.bind (fun a => .done (f a)))).substitute sub
    let b := base.substitute sub
    q.run g = f (b.run g) ∧ q.requests g = b.requests g ∧
      q.localCost g = fee + b.localCost g := by
  simp only [Query.run_substitute,Query.run,Query.run_bind,Query.requests_substitute,
    Query.requests,Query.requests_bind,List.append_nil,Query.localCost_substitute,
    Query.localCost,Query.localCost_bind,Nat.add_zero,Nat.add_assoc,true_and]

variable (F : FirstBlock k T) (R : SecondBlock k U)

theorem pair (hsize : T.Sized) (hd : 5 ≤ d) (x : Faithful.Input d) (hs : 1 < x.degree)
    (g : Replies p x)
    (hg : ∀ y : Proposal p x, y.val.Good (g y))
    (hf : ∀ j : First p x, j.val.Good (Query.induced (U d hd x) g j)) :
    let t := prefixSelector.choose hd x hs
    let q := (T d hd x hs).substitute (U d hd x)
    let N := x.degree+2+d+q.localCost g
    ∃ m, Eval (channel k x g) (pairCode F.code R.code)
      (live x.degree (FrameTable.Promotion.output t))
      (live x.degree (t.promote.encodeReply (q.run g))) (q.requests g) m ∧
      m ≤ F.A*(R.factor*(3+F.A)^R.power+1)*N^(F.b+max 1 F.b*R.power) := by
  intro t q N
  let f := Query.induced (U d hd x) g
  have hF : (T d hd x hs).localCost f ≤ q.localCost g := by
    unfold q
    rw [Query.localCost_substitute]
    exact Nat.le_add_right _ _
  obtain ⟨n,run,hn⟩ := F.run d hd x hs f hf
  have hi : n ≤ F.A*N^F.b := hn.trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_left hF _) _))
  let log := fun j => (U d hd x j).requests g
  have resolve : ∀ j ∈ (T d hd x hs).requests f, ∀ w : Bits,
      w.length ≤ ((live x.degree (FrameTable.Promotion.output t) (witness k d)).reg
        (buffer k).saved).length+n →
      ∃ m, Eval (channel k x g) (.seq (.basic FrameTable.Single.prepare) R.code)
        ((firstChannel k x f).before j w) ((firstChannel k x f).after j w) (log j) m ∧
        m ≤ R.factor*(3*N+n)^R.power := by
    intro j hj w hw
    rw [live_spare,List.length_nil,Nat.zero_add] at hw
    obtain ⟨hc,hJ⟩ := hsize d hd x hs f j hj
    have hdg : j.val.degree+2 ≤ q.localCost g := hJ.trans hF
    have hcost : (U d hd x j).localCost g ≤ q.localCost g :=
      substitution_fee _ _ _ j hj
    obtain ⟨m,r,hm⟩ := R.expanded hd x j hc g hg w
    exact ⟨m,r,hm.trans (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_left (by unfold N; omega) _))⟩
  obtain ⟨m,r,hm⟩ := run.substitute (D := channel k x g) rfl (witness k d) log resolve
  unfold q
  rw [Query.run_substitute,Query.requests_substitute]
  exact ⟨m,r,substitution_price (by omega) hi hm⟩

/-- Compile the canonical entry, both ordinary blocks, their calls and
their agreement with the charged plan. -/
def combine (e : ℕ) (hsize : T.Sized) (hT : T.Correct) (hU : U.Correct) :
    Algorithm k (ordinary T U e) where
  code := blocks k F.code R.code
  A := 1+(partition k).coefficient+F.A*(R.factor*(3+F.A)^R.power+1)
  b := max (partition k).power (F.b+max 1 F.b*R.power)
  run := by
    intro d hd x hs hp g hg
    let t := prefixSelector.choose hd x hs
    have hf := hU d hd x g hg
    obtain ⟨n,hr,hn⟩ := pair F R hsize hd x hs g hg hf
    have left := Eval.basic (C := channel k x g)
      ((partition k).enter x hd hs hp)
      (fun a => live_clean a _ _)
    have both := Eval.seq left hr
    rw [List.nil_append] at both
    have hgood : t.promote.Good (((T d hd x hs).substitute (U d hd x)).run g) := by
      rw [Query.run_substitute]
      exact hT d hd x hs _ hf
    obtain ⟨ha,hb,hc⟩ := finish (T d hd x hs) (U d hd x) t.recover (t.conversionFee e) g
    dsimp only [ordinary]
    rw [ha,FrameTable.Promotion.recover_word _ _ hgood,hb,hc]
    exact ⟨_,both,sum_bound (by omega) (by omega) (by omega) le_rfl hn⟩

end GI.Enumeration.Large
