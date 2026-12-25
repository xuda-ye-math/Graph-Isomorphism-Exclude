module

public import GIReduce.Bound.Ordinary.TopPrincipal.Batch
public import GIReduce.Bound.Ordinary.Elementary.Allowance

@[expose] public section

/-!
# Submitting the single ambient table

The finite compatibility test precedes the ordinary table procedure.
An unsuccessful test rejects an invalid trace. Under exact homogeneous
replies the test always succeeds and the shortened table answer recovers
the original vector transporter.
-/

namespace GI.Faithful.Ordinary.TopPrincipal

open GI.Bound GI.Tables GI.FiniteAlgebra.Transport Elementary

variable {d p : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {N : GI.Vector.Affine.Frame.{0,0} p P d} {j : Internal d}
    {F : Frame j} {hd : 5 ≤ d} {c : Rules} {r : Rates}
    (hg : GammaHat d N.G) (hz : N.Bounds (j.single hd).measure)
    (ht : Nat.clog 2 (Nat.card N.G) ≤ F.topLog)
    (H : Matching.Support c r Available.extent j) (T : Tables.Reduction r d)
    (C : N.Restriction) (M : C.Grid)

def finish : Query (fun u : F.Request c => u.val.Reply) N.Clipped :=
  if hp : C.passes M hg = true then
    (Available.run hg hz (C.small M hg hz hp) ht H T).bind fun z => .done (N.clip z)
  else .done N.reject

variable (f : ∀ u : F.Request c, u.val.Reply)

theorem finish_good (hT : T.Correct) (hp : T.Priced)
    (hs : N.action.Simple) (x : N.VectorPair) (hM : C.GoodGrid x.source x.target M)
    (hf : ∀ u ∈ (finish hg hz ht H T C M).requests f, u.val.Good (f u)) :
    x.Good ((finish hg hz ht H T C M).run f).data := by
  have hb := C.pass_of_good x.source x.target M hg hM
  simp only [finish,dite_eq_left hb,Query.run_bind,Query.run,Query.requests_bind,
    Query.requests,List.append_nil] at hf ⊢
  have he := Available.correct hg hz (C.small M hg hz hb) ht H T f hT hp hf
  have hc := he.2
  refine ⟨?_,(N.clip _).short⟩
  rw [GI.Vector.Affine.Frame.clip_eq _ (by
    rw [Nat.card_eq_fintype_card,← sq]
    exact hc)]
  exact he.1.trans (C.checked_exact x.source x.target M hg hs hM hb)

theorem finish_priced (hp : T.Priced) :
    (finish hg hz ht H T C M).localCost f ≤ (Available.work r).eval (Scales.mk d).F j.measure ∧
    ((finish hg hz ht H T C M).requests f).length ≤
      (Available.calls r).eval (Scales.mk d).P j.measure := by
  unfold finish
  split
  · rename_i h
    rw [Query.localCost_bind,Query.localCost,Nat.add_zero,Query.requests_bind,
      Query.requests,List.append_nil]
    exact Available.priced hg hz (C.small M hg hz h) ht H T f hp
  exact ⟨Nat.zero_le _,Nat.zero_le _⟩

end GI.Faithful.Ordinary.TopPrincipal
