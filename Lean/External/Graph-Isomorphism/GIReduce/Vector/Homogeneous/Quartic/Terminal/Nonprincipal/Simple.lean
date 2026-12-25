module

public import GIReduce.Vector.Homogeneous.Quartic.Terminal.Nonprincipal.Screen

@[expose] public section

/-!
# Simple affine transport with a hidden denominator

The first screen either answers outright, calls one linear transport
on nonzero vectors, or builds one visible compatible table. All calls
remain on the common ambient cover.
-/

namespace GI.Vector.Homogeneous.Terminal.Nonprincipal

open GI.Faithful GI.Tables GI.Bound GI.Quartic
open GI.Vector.Affine.Job.Seed

variable {p d n a : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {N M : Affine.Frame.{0,0} p P d} {L : Type} [Group L] {μ : N.G →* L}
    {r : Rates} {wp cp wt ct : Monomial}

noncomputable def simple (hd : 5 ≤ d) (aut : GI.Simple.ExceptionalAut.{0} d a)
    (T : TablesAt N μ n r (fullTableSize.eval (Scales.mk d).P n)
      (wt.eval (workScale d) n) (ct.eval (Scales.mk d).P n))
    (i : Subframe N μ M) (hz : M.Bounds n) (hs : M.action.Simple)
    (A : ∀ v : M.VectorPair, Stage d n r (Relative.presentation N) μ v.Good
      (wp.eval (workScale d) n) (cp.eval (Scales.mk d).P n))
    (x : Affine.Job M) (hf : ∀ g ∈ (μ.comp i.into).ker, x.f g = 0) :
    Stage d n r (Relative.presentation N) μ x.Good
      ((simpleWork a wp wt).eval (workScale d) n) ((simpleCalls cp ct).eval (Scales.mk d).P n) := by
  let o := x.screen (projectedCap d n) hs
  have h₂ := (by decide : 2 ≤ 16).trans hz.large
  have hw := Monomial.plus_eval wp ((fullTablePrice a).plus wt) (work_pos d) h₂
  have hc := Monomial.plus_eval cp ct (Scales.mk d).P_pos h₂
  have total := Monomial.plus_eval scanPrice (tailWork a wp wt) (work_pos d) h₂
  refine Stage.widen (Stage.charge ?_ (scanFee o))
    ((Nat.add_le_add (scan_priced hd hz o) le_rfl).trans total) le_rfl
  cases o.out with
  | inl z =>
    exact (Stage.done z.answer ⟨z.correct,z.short⟩).widen (Nat.zero_le _) (Nat.zero_le _)
  | inr z =>
    obtain ⟨z,hl⟩ := z
    cases z with
    | linear v hv =>
      have cap : 0 < projectedCap d n :=
        Nat.mul_pos (Scales.mk d).F_pos ((by decide : 0 < 16).trans_le hz.large)
      obtain ⟨h₁,h₂⟩ := hl.down.moving cap v hv
      let y : M.VectorPair := ⟨v,x.target+v,h₁,h₂⟩
      refine ((A y).weaken ?_).widen ((Nat.le_add_right _ _).trans hw)
        ((Nat.le_add_right _ _).trans hc)
      exact fun _ hy => ⟨hy.1.trans (x.linear_fiber hv).symm,hy.2⟩
    | perfect w hn =>
      let t := T i hz (w.fullTable aut hs hn)
        (w.full_visible aut hs hn (μ.comp i.into) i.fixed hf) (w.full_measure aut hs hn hz)
      have hpair := Monomial.plus_eval (fullTablePrice a) wt (work_pos d) h₂
      refine ((t.weaken ?_).charge (w.fullFee aut hs hn)).widen
        (((Nat.add_le_add (w.full_priced aut hs hn hd hz) le_rfl).trans hpair).trans
          ((Nat.le_add_left _ _).trans hw)) ((Nat.le_add_left _ _).trans hc)
      exact fun _ hy => w.full_exact aut hs hn hy

end GI.Vector.Homogeneous.Terminal.Nonprincipal
