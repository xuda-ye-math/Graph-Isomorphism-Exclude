module

public import GIReduce.Abelian.Preliminary.Quartic.Marks.Price.Options
public import GIReduce.Bound.Enumeration.Ordinary.Actions

@[expose] public section

/-!
# Paying for a complete local comparison from the common late tariff

The panel needs only numerical bounds on its row count and uniform
width. No correspondence between the panel and a particular factor
decomposition of the frame is necessary.
-/

namespace GI.Faithful.Linked.Panel

open GI.Bound GI.Simple GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
  GI.Faithful.Ordinary.Frame.Stage GI.Faithful.Ordinary.Frame.Enumeration

variable {G H Q : Type} [Group G] [Group H] [Group Q] {d a s k w e : ℕ}
    {D : Window Q k (k*w)} (P : Panel D G) (B : Panel D H)
    (M : Numbered d (s+k*w) G) (N : Numbered d (s+k*w) H) (U : Numbered d s Q)
    {j u : Internal d} {R : Frame j} {F : Frame u}
    {p : Monomial} {r : Tables.Rates} {c : Rules}

theorem heavy_priced_enumeration {t : Raised.Plan} (hd : 5 ≤ d) (ha : 126 ≤ t.a)
    (scope : R.Raised F (OrbitSolver.domain t) t.depth)
    (fits : Raised.Late.Fits j (Paired.tariff t.a (OrbitSolver.domain t) t.depth t.rates) t.other)
    (hs : s ≤ u.measure) (hk : k ≤ u.measure^(13*12))
    (hw : w ≤ (F.maxLog + 1) * (Scales.mk d).P^(33+t.a))
    (ht : Nat.clog 2 (Nat.card Q) ≤ F.topLog)
    (hr : ∀ i, Nat.card {p : Fin (k*w) // D.owner p = i} ≤ w) :
    (P.paired B M N U).FocusOptions R t.rules t.rates
      (Raised.width t.a (OrbitSolver.domain t)) w ∧
    (Paired.work t.rates (Raised.width t.a (OrbitSolver.domain t))).eval (Scales.mk d).F
      j.measure ≤ localWork t.other j ∧
    (Input.linkedCalls t.rates (Raised.width t.a (OrbitSolver.domain t))).eval (Scales.mk d).P
      j.measure ≤ localCalls t.other j := by
  have permit := (Paired.supplied t.a (OrbitSolver.domain t) t.depth t.rates j).widen
    (fits.toRulesWithin.trans (t.other_within j))
  exact ⟨P.heavy_options B M N U ha scope permit hs hk hw ht hr,
    fits.localWork.trans (previous_work hd t.other j),fits.localCalls⟩

end GI.Faithful.Linked.Panel
