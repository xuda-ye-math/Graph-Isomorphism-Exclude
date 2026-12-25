module

public import GIReduce.Bound.Ordinary.TopPrincipal.Price

@[expose] public section

/-!
# Principal descent on the reached restriction only

Some extra geometric invariants refer to the specific packing built by
the chain algorithm. The local procedure here is required only on its
actual last frame. No test for equality of packings is needed.
-/

noncomputable section

namespace GI.Faithful.Ordinary.TopPrincipal

open GI.Bound GI.Tables Elementary

variable {d p a : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {N : GI.Vector.Affine.Frame.{0,0} p P d} {j : Internal d}
    {F : Frame j} {hd : 5 ≤ d} {q : Rules} {r : Rates}
    (hg : GammaHat d N.G) (hz : N.Bounds (j.single hd).measure)
    (ht : Nat.clog 2 (Nat.card N.G) ≤ F.topLog)
    (H : Matching.Support q r Available.extent j) (T : Tables.Reduction r d)
    (h : Simple.ExceptionalAut.{0} d a) (hs : N.action.Simple)
    (R : ℕ) (x : N.VectorPair)

abbrev reached (hn : 0 < N.dimension) := (N.chain h R hs hn).result

abbrev Last (F : Frame j) (q : Rules) (C : N.Restriction) :=
  C.child.VectorPair → Query (fun u : F.Request q => u.val.Reply) C.child.Raw

variable (A : Last F q (reached h hs R x.positive).last)

def principalAt : Query (fun u : F.Request q => u.val.Reply) N.Raw :=
  let t := N.chain h R hs x.positive
  let C := t.result.last
  .charge (t.charge + C.gridCharge (j.single hd).measure) <|
    ((C.batch x.source x.target).substitute A).bind fun M =>
      (finish hg hz ht H T C M).bind fun z => .done z.data

variable (f : ∀ u : F.Request q, u.val.Reply)

theorem principal_good_of_reached (hT : T.Correct) (hp : T.Priced)
    (hA : ∀ y, (∀ u ∈ (A y).requests f, u.val.Good (f u)) → y.Good ((A y).run f))
    (hf : ∀ u ∈ (principalAt hg hz ht H T h hs R x A).requests f, u.val.Good (f u)) :
    x.Good ((principalAt hg hz ht H T h hs R x A).run f) := by
  let C := (reached h hs R x.positive).last
  simp only [principalAt,Query.requests,Query.requests_bind,List.append_nil] at hf
  have hm : C.GoodGrid x.source x.target (((C.batch x.source x.target).substitute A).run f) := by
    rw [Query.run_substitute]
    apply C.batch_exact
    intro y hy
    exact hA y fun u hu => hf u (List.mem_append_left _ (by
      rw [Query.requests_substitute]
      exact List.mem_flatMap.mpr ⟨y,hy,hu⟩))
  simp only [principalAt,Query.run,Query.run_bind]
  exact finish_good hg hz ht H T C _ f hT hp hs x hm
    (fun u hu => hf u (List.mem_append_right _ hu))

theorem principal_priced_of_reached {u v : Monomial} (hp : T.Priced)
    (hA : ∀ y, (A y).localCost f ≤ u.eval (Scales.mk d).F j.measure ∧
      ((A y).requests f).length ≤ v.eval (Scales.mk d).P j.measure) :
    (principalAt hg hz ht H T h hs R x A).localCost f ≤
      (principalWork r u).eval (Scales.mk d).F j.measure ∧
    ((principalAt hg hz ht H T h hs R x A).requests f).length ≤
      (principalCalls r v).eval (Scales.mk d).P j.measure := by
  let t := N.chain h R hs x.positive
  let C := t.result.last
  let w := C.batch x.source x.target
  let M := (w.substitute A).run f
  obtain ⟨hw,hc,_⟩ := C.batch_bound x.source x.target (Query.induced A f) hz
  have hw' := (Query.map_sum_le (w.requests (Query.induced A f))
    (fun y => (A y).localCost f) _ (fun y _ => (hA y).1)).trans
    (Nat.mul_le_mul_right _ hc)
  have hc' := (Query.flatMap_length_le (w.requests (Query.induced A f))
    (fun y => (A y).requests f) _ (fun y _ => (hA y).2)).trans
    (Nat.mul_le_mul_right _ hc)
  obtain ⟨htw,htc⟩ := finish_priced hg hz ht H T C M f hp
  have h₂ := (by decide : 2 ≤ 16).trans j.min_measure
  simp only [principalAt,Query.localCost,Query.localCost_bind,Nat.add_zero,
    Query.requests,Query.requests_bind,List.append_nil,List.length_append]
  constructor
  · apply le_trans _ (Monomial.plus_eval _ _ (Scales.mk d).F_pos h₂)
    apply Nat.add_le_add (setup_bound hz R t)
    apply le_trans _ (Monomial.plus_eval _ _ (Scales.mk d).F_pos h₂)
    rw [Monomial.product_eval,Query.localCost_substitute,Nat.eq_zero_of_le_zero hw,zero_add]
    exact Nat.add_le_add (hw'.trans (Nat.mul_le_mul_right _ (multiplicity_bound hz _))) htw
  apply le_trans _ (Monomial.plus_eval _ _ (Scales.mk d).P_pos h₂)
  rw [Monomial.product_eval,Query.requests_substitute]
  exact Nat.add_le_add (hc'.trans (Nat.mul_le_mul_right _ (multiplicity_bound hz _))) htc

end GI.Faithful.Ordinary.TopPrincipal
