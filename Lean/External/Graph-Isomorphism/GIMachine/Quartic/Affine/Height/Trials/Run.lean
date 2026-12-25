module

public import GIMachine.Quartic.Affine.Height.Trials.Node

@[expose] public section

/-!
# Why accepted and rejected trials produce the prescribed list

A successful descent changes the group but leaves the list of visible
permutations unchanged. On a stationary state the factorial screen
and maximal-subgroup test distinguish bounded enumeration from failure.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Height.Trial.Node

open GI.Service GI.Tables.Fixed GI.Tables.Fixed.Recognition GI.Height.Compute

variable (f : Node)

theorem child_answer (h : f.descend) : (f.child h).answer = f.answer := by
  have hk := (Nat.sub_add_cancel (f.positive h.1)).symm
  have hs := f.screened h.1
  rw [hk] at hs
  conv_rhs => rw [answer,hk,Detect.trials]
  split
  next he => simp [hs] at he
  next v he =>
    obtain rfl := Option.some.inj (he.symm.trans hs)
    dsimp only
    erw [dite_eq_left h.2.1,dite_eq_left h.2.2]
    dsimp only [Detect.restore]
    rw [List.map_map]
    rfl

theorem listed (h : f.enumerate) : f.answer =
    (Codec.permutation f.v.n).list.put
      ((Numbering.elements f.s (f.v.D.order f.s)).map f.v.act) := by
  have hk := (Nat.sub_add_cancel (f.positive h.1)).symm
  have hs := f.screened h.1
  rw [hk] at hs
  rw [answer,hk,Detect.trials]
  split
  next he => simp [hs] at he
  next v he =>
    obtain rfl := Option.some.inj (he.symm.trans hs)
    dsimp only
    erw [dite_eq_right h.2]

theorem affordable (h : f.enumerate) :
    f.v.D.order f.s ≤ listingBound f.k f.v.n := by
  have bound := Detect.affordable f.v.D f.s f.hs (f.screened h.1) (le_of_not_gt h.2)
  rw [listed_length f.v.D f.s f.hs,← order_eq f.v.D f.s f.hs,f.v.size] at bound
  exact bound

theorem rejected (h : ¬f.descend) (g : ¬f.enumerate) :
    f.answer = (Codec.permutation f.v.n).list.put [] := by
  rw [answer]
  cases hk : f.k with
  | zero => rw [Detect.trials]; rfl
  | succ k =>
    rw [Detect.trials]
    split
    next _ => rfl
    next v he =>
      have hd : f.degree = v := by rw [degree,hk,he]; rfl
      have hp : 0 < f.degree := by
        rw [hd]
        exact (by decide : 0 < 5).trans_le (Detect.degree_spec he).1
      have hl : f.large := Classical.byContradiction fun hn => g ⟨hp,hn⟩
      have hr : ¬ 1 < f.lower.D.order f.residual.val := fun ht => h ⟨hp,hl,ht⟩
      unfold large at hl
      rw [hd] at hl
      dsimp only
      erw [dite_eq_left hl,dite_eq_right hr]
      rfl

theorem restored (j : ℕ) : (advance^[j] f).answer = f.answer := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply',advance]
    split
    · exact (child_answer _ ‹_›).trans ih
    · exact ih

theorem settled (j : ℕ) (h : f.k ≤ j) : ¬(advance^[j] f).descend := by
  induction j generalizing f with
  | zero => exact fun hx => (f.positive hx.1).not_ge h
  | succ j ih =>
    by_cases hx : f.descend
    · rw [Function.iterate_succ_apply,advance,dite_eq_left hx]
      exact ih _ (Nat.sub_le_iff_le_add.mpr h)
    · have he : advance f = f := by rw [advance,dite_eq_right hx]
      rw [Function.iterate_fixed he]
      exact hx

end GI.RAM.First.Quartic.Inflation.Affine.Height.Trial.Node
