module

public import Isomorphism.First.Quartic.Large.Second.Lengths

@[expose] public section

/-!
# One local polynomial bound for the whole dialogue

The short charge is positive on every occurrence. Count repeated calls
separately. The measure of the compact intermediate presentation, the
single-frame word and every short reply fit a common polynomial.
-/

namespace GI.Quartic.Large.Whole

open GI.RAM GI.RAM.Formula
open GI.Faithful.Ordinary (Rules whole whole_exact)

def volume (n : ℕ) := n + 16*n^15 + wires n + n^5 + 1

theorem volume_poly : Poly volume :=
  (((Poly.input.add ((Poly.const 16).mul (poly_pow 15))).add wires_poly).add
    (poly_pow 5)).add (Poly.const 1)

theorem volume_bound :
    ∃ A b : ℕ, ∀ n : ℕ, 0 < n → volume n ≤ A*n^b := by
  obtain ⟨A,b,h⟩ := volume_poly
  refine ⟨A*2^b,b,?_⟩
  intro n hn
  rw [Nat.mul_assoc,← Nat.mul_pow]
  exact (h n).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))

theorem compact {d : ℕ} (j : Faithful.Internal d) (hc : j.Compact) {N : ℕ}
    (hn : j.degree+2 ≤ N) :
    j.measure ≤ N^5 ∧ (shortWord (whole j)).length ≤ 16*N^15 := by
  have h := (j.compressed_size hc).trans (Nat.pow_le_pow_left hn _)
  refine ⟨h,(FrameTable.Single.word_length j).trans ?_⟩
  rw [show 15 = 5*3 from rfl,Nat.pow_mul]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h _)

private theorem count {Q : Type} (l : List Q) (f : Q → ℕ) (h : ∀ q, 1 ≤ f q) :
    l.length ≤ (l.map f).sum := by
  induction l with
  | nil => exact le_rfl
  | cons q l ih =>
    rw [List.length_cons,List.map_cons,List.sum_cons]
    have := h q
    omega

variable {d : ℕ} {c : Rules} (hd : 5 ≤ d) (x : Faithful.Input d)
    (e : ℕ) (layers : Bound.Monomial) (P : Projections c)
    (i : First (Exact.parameters c e layers) x) (g : Replies (Exact.parameters c e layers) x)
    (q : Query (fun z : (whole i.val).Request c => z.val.Reply) i.val.Reply)

theorem input_fee (z : (whole i.val).Request c) :
    z.val.measure ≤ (request hd x e layers P i z).localCost g :=
  (Nat.le_add_left _ _).trans (dispatch_fee (p := Exact.parameters c e layers) hd (P d hd)
    x i (Exact.asSecond hd e layers i.val z) g)

theorem covered :
    let f := Query.induced (request hd x e layers P i) g
    q.localCost f + (q.requests f).length ≤
      (q.substitute (request hd x e layers P i)).localCost g := by
  intro f
  rw [Query.localCost_substitute]
  refine Nat.add_le_add_left (count _ _ ?_) _
  intro z
  exact (by decide : 1 ≤ 16).trans (z.val.min_measure.trans (input_fee hd x e layers P i g z))

theorem answers (hp : (P d hd).Correct)
    (hg : ∀ y : Proposal (Exact.parameters c e layers) x, y.val.Good (g y))
    (z : (whole i.val).Request c) :
    z.val.Good (Query.induced (request hd x e layers P i) g z) :=
  dispatch_good (p := Exact.parameters c e layers) hd (P d hd) x i
    (Exact.asSecond hd e layers i.val z) g hp hg

theorem packet {N : ℕ} (hn : (q.substitute (request hd x e layers P i)).localCost g ≤ N)
    (hp : (P d hd).Correct)
    (hg : ∀ y : Proposal (Exact.parameters c e layers) x, y.val.Good (g y)) :
    let f := Query.induced (request hd x e layers P i) g
    ∀ z ∈ q.requests f, (z.val.wireReply (f z)).length ≤ wires N := by
  intro f z hz
  have h := substitution_fee q (request hd x e layers P i) g z hz
  exact reply_size z.val (f z) (answers hd x e layers P i g hp hg z)
    ((input_fee hd x e layers P i g z).trans (h.trans hn))

end GI.Quartic.Large.Whole
