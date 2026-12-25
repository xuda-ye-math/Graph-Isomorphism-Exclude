module

public import GIMachine.First.Image.Descent
public import GIReduce.Table.Fixed.Estimates.Search.Price

@[expose] public section

/-!
# The three branches of the first-factor splitter

After a failed seed search, either the exhaustive list fits under the
cap, or the section is perfect. In the latter case an abelian section
would act regularly and would fit under the cap after all.
-/

namespace GI.RAM.First.Image

open Tables Tables.Fixed GI.ChiefStep

variable {d k : ℕ} {x : ImageTask d k} (r t : Rates) (U : Node x)
    (lt : (Node.bot x).group < U.group)

def response (lt : (Node.bot x).group < U.group) :=
  (select U lt (((AtomSearch.search r d k).run t x (Node.bot x) U lt).1)).upper

theorem response_seed (g : x.P) (hg : (Node.bot x).find U U.seeds = some g) :
    response r t U lt = (Node.bot x).grow g := by
  unfold response Search.run
  dsimp only
  split
  · rename_i v hv
    have := Option.some.inj (hv.symm.trans hg)
    subst v
    rfl
  · grind

theorem response_small (hm : (Node.bot x).find U U.seeds = none)
    (le : (Node.bot x).width U ≤ SplitWork.threshold x) :
    response r t U lt = (select U lt ((Node.bot x).exhaustive U lt)).upper := by
  unfold response Search.run
  dsimp only
  split
  · grind
  · rw [dite_eq_left le]

theorem not_abelian (lt : (Node.bot x).group < U.group)
    (wide : ¬ (Node.bot x).width U ≤ SplitWork.threshold x) :
    ¬IsMulCommutative (sectionGroup (Node.bot x).group U.group) :=
  fun ha => wide ((U.first_eligible lt ha).trans (SplitWork.fourth x))

theorem hard (lt : (Node.bot x).group < U.group)
    (hm : (Node.bot x).find U U.seeds = none)
    (wide : ¬ (Node.bot x).width U ≤ SplitWork.threshold x) : (Node.bot x).Hard U :=
  ⟨lt,Nat.lt_of_not_ge wide,hm,
    ((Node.bot x).dichotomy U lt.le hm).resolve_left (not_abelian U lt wide)⟩

theorem response_large (h : (Node.bot x).Hard U) :
    response r t U h.strict = (select U h.strict
      ((Node.bot x).useAtom U h.strict h.perfect ((Node.bot x).findAtom U h.strict))).upper := by
  have hm := h.missed
  have wide := h.wide.not_ge
  have ha := not_abelian U h.strict wide
  unfold response Search.run
  dsimp only
  split
  · grind
  · rw [dite_eq_right wide]
    rw [dite_eq_right ha]
    rfl

end GI.RAM.First.Image
