module

public import GIReduce.Bound.Ordinary.TopPrincipal.Fourth.Charge

@[expose] public section

/-!
# One homogeneous vector query over the original cover

Only the compatible table reduction has external requests. The label
calls and scalar recovery are separately charged local computations.
-/

noncomputable section

namespace GI.Faithful.Ordinary.TopPrincipal.Fourth

open GI.Bound GI.Tables GI.Vector.Affine.Frame.Coordinate

def tableWork (r : Rates) (a : ℕ) :=
  (Table.price r).work.substitute (Matching.packet (Matching.extent a)).asWork

def calls (r : Rates) (a : ℕ) :=
  (Table.price r).calls.substitute (Matching.packet (Matching.extent a))

def work (r : Rates) (a : ℕ) (u : Monomial) := (localWork u).plus (tableWork r a)

variable {d p a b : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {N : GI.Vector.Affine.Frame.{0,0} p P d} {j : Internal d} {F : Frame j} {hd : 5 ≤ d}
    {q : Rules} {r : Rates} (hg : GammaHat d N.G)
    (hz : N.Bounds (j.single hd).measure) (hm : N.dimension ≤ j.measure^2)
    (ht : Nat.clog 2 (Nat.card N.G) ≤ F.topLog) (hs : N.action.Simple)
    (H : Matching.Support q r (Matching.extent a) j) (T : Tables.Reduction r d)
    (E : Engine N b) (x : N.VectorPair)

def run : Query (fun u : F.Request q => u.val.Reply) N.Raw :=
  .charge (fee E x) <|
    (Table.run T (limits hz hm E x hg ht H)).bind fun z => .done (finish hs x z)

variable (f : ∀ u : F.Request q, u.val.Reply)

theorem correct (hT : T.Correct) (hp : T.Priced)
    (hf : ∀ u ∈ (run hg hz hm ht hs H T E x).requests f, u.val.Good (f u)) :
    x.Good ((run hg hz hm ht hs H T E x).run f) := by
  simp only [run,Query.requests,Query.requests_bind,List.append_nil] at hf
  simp only [run,Query.run,Query.run_bind]
  exact E.correct x hs _ (Table.correct T (limits hz hm E x hg ht H) f hT hp hf)

theorem priced (hp : T.Priced) {u : Monomial} (hb : b ≤ u.eval (Scales.mk d).F j.measure) :
    (run hg hz hm ht hs H T E x).localCost f ≤ (work r a u).eval (Scales.mk d).F j.measure ∧
    ((run hg hz hm ht hs H T E x).requests f).length ≤ (calls r a).eval (Scales.mk d).P j.measure := by
  obtain ⟨hw,hc,_⟩ := Table.priced T (limits hz hm E x hg ht H) f hd hp
  have he := measure hz hm E x hg a
  simp only [run,Query.localCost,Query.localCost_bind,Nat.add_zero,
    Query.requests,Query.requests_bind,List.append_nil]
  constructor
  · apply le_trans _ (Monomial.plus_eval _ _ (Scales.mk d).F_pos
      ((by decide : 2 ≤ 16).trans j.min_measure))
    rw [tableWork,Monomial.substitute_eval]
    apply Nat.add_le_add (fee_le hz hm E x hb)
    exact hw.trans (Monomial.mono_size _ _ (he.trans
      ((Matching.packet (Matching.extent a)).work_eval (sc := Scales.mk d)
        ((by decide : 2 ≤ 5).trans hd) _)))
  rw [calls,Monomial.substitute_eval]
  exact hc.trans (Monomial.mono_size _ _ he)

end GI.Faithful.Ordinary.TopPrincipal.Fourth
