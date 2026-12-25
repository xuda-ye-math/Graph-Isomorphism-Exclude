module

public import GITheory.FPT.Ledger
public import GIReduce.Bound.Ordinary.Nonprincipal.Ordinary.Quartic.Growth

@[expose] public section

/-!
# Paying for doubled width and the unchanged top

A paired child is allowed twice the width of the larger original
slot type. Charge doubled row width to volume when the ordinary
slots are largest and to the parent's weight otherwise.
-/

namespace GI.Abelian.Preliminary.Paired

open GI.Faithful GI.Faithful.Ordinary.Frame GI.Height Subgroup

variable {n t d w A : ℕ} {H : Subgroup (Perm (n+n))} {G : Type} [Group G]
    {Q : Subgroup (Perm t)} {I : Type} [Fintype I] [DecidableEq I]
    {C : Cover.Chart H Q I (n+n)} {U : I → Type} [∀ i, Group (U i)]
    {q : H →* G} {π : G →* Q} {e : π.ker ≃* (∀ i, U i)} {N : List H}
    {v : I → ℕ} (K : I → Type) [∀ i, Group (K i)] [∀ i, Finite (K i)]
    (h : C.Cut q π e N) (B : List H) (hb : listGroup B = ⊤) (hg : GammaHat d G)
    (z : Test H) (L : C.Layout) (data : h.Geometry L) (hw : L.Bounded (2 * max w t) t)

include hw in
theorem growth (hm : (h.frame B hb hg z L data).taskMass ≤ GI.CFSG.Scale.ledger * total v) :
    Mixed.Growth A (state K v Q w n t) (Mixed.ordinary (h.frame B hb hg z L data)) := by
  let x := state K v Q w n t
  let y := Mixed.ordinary (h.frame B hb hg z L data)
  have hm' : y.mass ≤ GI.CFSG.Scale.ledger * x.mass := hm
  have hd : y.topDomain ≤ x.weight A := x.domain_le A
  have hc : y.cover ≤ GI.CFSG.Scale.massGrowth * x.cover := by
    change n+n ≤ GI.CFSG.Scale.massGrowth*n
    rw [← two_mul]
    exact Nat.mul_le_mul_right _ ((by decide : 2 ≤ 2^49).trans GI.CFSG.Scale.massGrowth_ge)
  refine ⟨hm'.trans (Nat.mul_le_mul_right _ GI.CFSG.Scale.ledger_le_growth),
    hd.trans (Nat.le_mul_of_pos_left _ (by decide)),?_,.inl hc⟩
  have hh : y.width ≤ 2 * max w t :=
    (h.width_bound B hb hg z L data hw).trans (max_le le_rfl
      ((le_max_right _ _).trans (Nat.le_mul_of_pos_left _ (by decide))))
  rcases le_total t w with he | he
  · rw [max_eq_left he] at hh
    refine .inl ((Nat.mul_le_mul hh hm').trans ?_)
    rw [mul_mul_mul_comm, show 2 * GI.CFSG.Scale.ledger = GI.CFSG.Scale.massGrowth by
      unfold GI.CFSG.Scale.ledger GI.CFSG.Scale.massGrowth
      omega]
    exact Nat.le_refl _
  · rw [max_eq_right he] at hh
    exact .inr (hh.trans (Nat.mul_le_mul_left _ (x.domain_le A)))

end GI.Abelian.Preliminary.Paired
