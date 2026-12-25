module

public import GIReduce.Bound.Ordinary.Enlarge.Solver.Step.Cases

@[expose] public section

/-!
# Flattening the active controller

The route can ask the same open question more than once. Child
visits are concatenated in order. Only the visits in the certified
interval are used for correctness, work or call counts.
-/

noncomputable section

namespace GI.Faithful.Ordinary.Frame

open GI.Bound GI.Tasks GI.Faithful.Inflated

variable {d a k b : ℕ} {j u : Internal d} {R : Frame j} {F : Frame u}
    {C c q : Rules} {ht : F.Exact} {hd : 5 ≤ d} {r : Tables.Rates}
    {v w : Monomial}
universe n i

variable {B : Branch.{n,i,0}} {x : B.Node}
    (go : B.Calls (fun z : R.Request C => z.val.Reply) x) {work calls : ℕ}

variable {go} (H : ∀ p : F.Open ht hd k, Piece go work calls p)
    (P : ActiveStep v w (fun p => (H p).body)) (f : R.ShortAnswers C)


namespace ActiveStep

def mixedVisits : List (B.Child x) := (P.visits f).flatMap (fun p => (H p).visits f)

theorem mixed_valid (hf : ValidShort f P.body)
    (hr : ∀ q ∈ mixedVisits H P f, ValidShort f (go q) → B.Good (B.next x q) ((go q).run f)) :
    u.Good (P.body.run f) := by
  apply P.valid f hf
  intro p hp hg
  exact (H p).valid f (P.inside f p hp) hg
    (fun q hq => hr q (List.mem_flatMap.mpr ⟨p,hp,hq⟩))

private theorem price_flat {I J : Type*} (l : List I) (g : I → List J)
    (a : I → ℕ) (z : J → ℕ) {n : ℕ}
    (h : ∀ p ∈ l, a p ≤ n + ((g p).map z).sum) :
    (l.map a).sum ≤ l.length * n + ((l.flatMap g).map z).sum := by
  induction l with
  | nil => simp
  | cons p l ih =>
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,List.flatMap_cons,
      List.map_append,List.sum_append]
    have ht := h p List.mem_cons_self
    have hh := ih (fun i hi => h i (List.mem_cons_of_mem _ hi))
    omega

theorem mixed_work : P.body.localCost f ≤ v.eval (Scales.mk d).F u.measure +
    (7+6*F.taskMass)*2 * work +
    ((mixedVisits H P f).map (fun q => (go q).localCost f)).sum := by
  apply (P.work f).trans
  rw [Nat.add_assoc]
  apply Nat.add_le_add_left
  exact (price_flat _ _ _ _ (fun p hp => (H p).localCost f (P.inside f p hp))).trans
    (Nat.add_le_add_right (Nat.mul_le_mul_right _ (P.count f)) _)

theorem mixed_calls : (P.body.requests f).length ≤ w.eval (Scales.mk d).P u.measure +
    (7+6*F.taskMass)*2 * calls +
    ((mixedVisits H P f).map (fun q => ((go q).requests f).length)).sum := by
  apply (P.calls f).trans
  rw [Nat.add_assoc]
  apply Nat.add_le_add_left
  exact (price_flat _ _ _ _ (fun p hp => (H p).requests f (P.inside f p hp))).trans
    (Nat.add_le_add_right (Nat.mul_le_mul_right _ (P.count f)) _)

end ActiveStep

end GI.Faithful.Ordinary.Frame
