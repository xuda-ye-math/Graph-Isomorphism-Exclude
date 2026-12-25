module

public import GIReduce.Vector.Homogeneous.Quartic.Terminal.Nonprincipal.Rows

@[expose] public section

/-!
# Executable simple affine transport at the quartic work scale

The first screen either answers outright, calls one linear transport
on nonzero vectors, or builds one visible compatible table. All calls
remain on the common ambient cover. Internal orbit lists never become
requests. The direct branch needs no bound on exceptional automorphisms.
-/

namespace GI.Vector.Homogeneous.Terminal.Nonprincipal

open GI.Faithful GI.Tables GI.Bound GI.Quartic
open GI.Vector.Affine.Job.Seed

def directTail (wp wt : Monomial) : Monomial := wp.plus (directPrice.plus wt)

def directWork (wp wt : Monomial) : Monomial := scanPrice.plus (directTail wp wt)

variable {p d n : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {N M : Affine.Frame.{0,0} p P d} {L : Type} [Group L] {μ : N.G →* L}
    {r : Rates} {wp cp wt ct : Monomial}

def simpleDirect (hd : 5 ≤ d)
    (T : TablesAt N μ n r (fullTableSize.eval (Scales.mk d).P n)
      (wt.eval (workScale d) n) (ct.eval (Scales.mk d).P n))
    (i : Subframe N μ M) (hz : M.Bounds n) (hs : M.action.Simple)
    (A : ∀ v : M.VectorPair, Stage d n r (Relative.presentation N) μ v.Good
      (wp.eval (workScale d) n) (cp.eval (Scales.mk d).P n))
    (x : Affine.Job M) :
    Stage d n r (Relative.presentation N) μ x.Good
      ((directWork wp wt).eval (workScale d) n) ((simpleCalls cp ct).eval (Scales.mk d).P n) := by
  let o := x.screen (projectedCap d n) hs
  have h₂ := (by decide : 2 ≤ 16).trans hz.large
  have hw := Monomial.plus_eval wp (directPrice.plus wt) (work_pos d) h₂
  have hc := Monomial.plus_eval cp ct (Scales.mk d).P_pos h₂
  have total := Monomial.plus_eval scanPrice (directTail wp wt) (work_pos d) h₂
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
      let s := Rows.build w hs hn
      let t := T i hz s.table (s.visible (μ.comp i.into) i.fixed hs) (s.measure hs hn hz)
      have hpair := Monomial.plus_eval directPrice wt (work_pos d) h₂
      refine ((t.weaken ?_).charge s.cost).widen
        (((Nat.add_le_add (s.priced hz hs hn) le_rfl).trans hpair).trans
          ((Nat.le_add_left _ _).trans hw)) ((Nat.le_add_left _ _).trans hc)
      exact fun _ hy => s.exact hs hy

end GI.Vector.Homogeneous.Terminal.Nonprincipal
