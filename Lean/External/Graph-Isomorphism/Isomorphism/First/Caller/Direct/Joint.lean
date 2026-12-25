module

public import Isomorphism.First.Caller.Primitive.Rebase
public import GIMachine.First.Direct.Wide

@[expose] public section

/-!
# The direct branch always executes a joint merge

The first nonabelian factor is transitive, so the parent has just
one child orbit and that action has the same order as the original
image. The overflow hypothesis therefore rules out both early exits.
The short-power theorem for this factor also makes the order-based
label constructor succeed inside its allowed auxiliary degree.
-/

namespace GI.Graph.FirstPlans.Frame.Layers.Primitive.Nonabelian

open GI.RAM GI.Tables GI.Tables.Fixed.Joint
open GI.Faithful (Numbered)

variable {G : Type} [Group G] {d p a : ℕ}
    {R : Numbered d p G} {t : Tables.Input G}
    (r : Rates) (hd : 5 ≤ d) (aut : Simple.ExceptionalAut.{0} d a)
    (x : Tables.Residual R t 10) (F : Fixed.First (Fixed.task x).image)
    (ha : ¬ IsMulCommutative F.U)

abbrev localRates (r : Rates) (a : ℕ) :=
  Fixed.Prefix.rates (Fixed.Prefix.baseRates r a) a

def one : Fixed.Cmd R (localRates r a) t (Answer x.acting) :=
  Fixed.Direct.one ((Fixed.Prefix.merge r hd aut).widen
    (Fixed.Prefix.fee (Fixed.Prefix.baseRates r a) a)) x F ha

abbrev sectionData := Section.ofJob x.scope (First.Direct.job x F ha)

abbrev proofWide :
    (sectionData x F ha).Wide (t.measure R) 10 :=
  Builder.wide x.scope t (First.Direct.job x F ha) (First.Direct.wide x F ha)

def labels : (sectionData x F ha).Labels :=
  OrderLocator.labels hd (proofWide x F ha) (Fixed.Radical.LocalCap.narrow_bound aut)
    (((OrderLocator.locate r hd aut.order).locate (sectionData x F ha)).1)

def setup :=
  ((OrderLocator.builder r hd aut 10).build (sectionData x F ha) (t.measure R)
    (proofWide x F ha)).2 +
    Builder.setup p (First.Direct.job x F ha).n * t.measure R ^ (OrderLocator.finalRates r a).operation

def reserve :=
  (First.Direct.job x F ha).setupUnits x.scope * t.measure R ^ (OrderLocator.finalRates r a).operation

theorem fits :
    (labels r hd aut x F ha).n ≤
      (OrderLocator.finalRates r a).auxiliary.eval (Scales.mk d).P (Nat.clog 2 (t.measure R)+1) := by
  have hp : p + 1 ≤ t.measure R := by have := t.header R; omega
  have hn : (sectionData x F ha).n ≤ (t.measure R)^4 :=
    (Fixed.task x).rows.trans (Nat.le_self_pow (by decide) _)
  obtain ⟨z,he,hz,_⟩ := OrderLocator.ready r hd aut (sectionData x F ha) _
    (proofWide x F ha) (t.min_measure R) hp hn ((Fixed.task x).first_short F ha)
  change some (labels r hd aut x F ha) = some z at he
  rw [Option.some.inj he]
  exact hz

def body : Fixed.Cmd R (localRates r a) t (Answer x.acting) :=
  .charge (reserve (a := a) r x F ha) (.charge (setup r hd aut x F ha)
    (Builder.merge x.scope t (First.Direct.job x F ha) (OrderLocator.finalRates r a)
      (by omega) (labels r hd aut x F ha) (fits r hd aut x F ha)))

theorem one_eq : one r hd aut x F ha = body r hd aut x F ha := by
  let j := First.Direct.job x F ha
  let D := OrderLocator.builder r hd aut 10
  let b := OrderLocator.finalRates r a
  let hd' : 1 ≤ d := by omega
  have hw := First.Direct.wide x F ha
  have hl : ¬ j.degree ≤ d := Nat.not_le.mpr hw.long
  have ho : ¬ j.order x.scope ≤ limit R t 10 := by
    rw [j.order_exact]
    exact Nat.not_le.mpr hw.order
  change (D.large b hd').dispatch hd' x.scope t j = _
  rw [Fixed.Large.dispatch,dite_eq_right hl,dite_eq_right ho]
  change Query.charge (reserve (a := a) r x F ha) (Builder.execute x.scope t j D b hd' hw) = _
  change Query.charge _ (Query.charge (setup r hd aut x F ha)
    (Builder.select x.scope t j b hd' (some (labels r hd aut x F ha)))) = _
  rw [Builder.select,dite_eq_left (fits r hd aut x F ha)]
  rfl

end GI.Graph.FirstPlans.Frame.Layers.Primitive.Nonabelian
