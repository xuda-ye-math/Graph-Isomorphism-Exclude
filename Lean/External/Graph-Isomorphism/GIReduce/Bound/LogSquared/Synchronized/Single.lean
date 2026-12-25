module

public import GIReduce.Abelian.Preliminary.Quartic.GeneralPair.AllCases
public import GIReduce.Bound.LogSquared.Synchronized.Selected

@[expose] public section

/-!
# An ordinary return handles both an empty layer and an inexpensive layer
-/
noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Synchronized
open GI.Bound GI.Tasks GI.Faithful GI.Faithful.Linked GI.Faithful.Ordinary
  GI.Faithful.Ordinary.Frame
open GI.Abelian GI.Abelian.Preliminary GI.Abelian.Preliminary.Match
open GI.Abelian.Preliminary.Match.Motion GI.FiniteAlgebra.Transport Track Focused
universe v z
theorem balance {F : Branch.{v,z,0}} {a : F.Node} {l : List (F.Child a)}
    {m : ℕ} (hk : (F.label a).kind = .preliminary) (hm : F.mass a = m)
    (h : (l.map (fun x => F.mass (F.next a x) ^ 4)).sum ≤
      (↑(GI.CFSG.Scale.ledger * m : ℕ) : ℝ)^4 + 32 * (↑(0 : ℕ) : ℝ)^4) : F.Allowance a l := by
  rw [Branch.Allowance,hk,ite_eq_right (by decide)]
  apply h.trans
  rw [hm,Nat.cast_mul,Nat.cast_zero,zero_pow (by decide : 4 ≠ 0),
    mul_zero,add_zero,mul_pow]
  have hc : GI.CFSG.Scale.ledger^4 ≤ 2^GI.CFSG.Scale.branchBits :=
    (Nat.le_mul_of_pos_left _ (by decide : 0 < 8)).trans_eq GI.CFSG.Scale.ledger_fourth
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity)


open GI.Service
variable {d n t : ℕ} {H : Subgroup (Perm n)} {Q : Subgroup (Perm t)}
    {I G : Type} [Group G] [Fintype I] [DecidableEq I] {C : Cover.Chart H Q I n}
    {K : I → Type} [∀ i, Group (K i)] {q : H →* G} {π : G →* Q}
    {e : π.ker ≃* (∀ i, K i)} (h : C.Valid q π e)
    (B : List H) (hb : listGroup B = ⊤) (hg : GammaHat d G)
    (z : Test H) (L : C.Layout) (data : h.plain_cut.Geometry L)
    [∀ i, Finite (K i)] (main : GI.CFSG)

universe i

variable {k m : ℕ} {j : Internal d} {R : Ordinary.Frame j} {c : Rules} {l u : ℕ}
    {X : Tariff.Auxiliary.{i}} {node : Track.Ticket R k ⊕ X.Job}
    (go : Track.Respond R k X c l u node)
    (r : Track.Reserve R k c u) (hd : 5 ≤ d) {state : Mixed.State}
    (reach : Track.Reaches R k state)
    (hl : (Track.family R k X).label node = state.label)
    (hk : ((Track.family R k X).label node).kind = .preliminary)
    {gate : Prop} {work calls : ℕ} (a fee : ℕ)
    (budget : returnCost j k a + fee + fee ≤ work) (one : 1 ≤ calls)
    (full : gate → listGroup C.invisible ≤ listGroup z.right.generators)
    (hm : (Track.family R k X).mass node = m)
    (finish : Tables.Answer H → (Track.family R k X).Reply node)
    (sound : gate → ∀ b, z.Correct b → (Track.family R k X).Good node (finish b))

def single
    (small : (h.plain_cut.frame B hb hg z L data).taskMass ≤ GI.CFSG.Scale.ledger * m)
    (edge : Mixed.Edge d (Track.weight d k) state
      (Mixed.ordinary (h.plain_cut.frame B hb hg z L data))) :
    After go gate (3*work) (3*calls) := by
  let D := h.plain_cut
  let p := Stages.Return.descend main (D.job_compact B hb hg z) r go reach hl
    (D.frame_exact B hb hg z L data) edge hd a
  let J := p.finish (done := fun b => gate → z.Correct b)
    (Cover.Chart.Cut.recover C.invisible z) fee
    (fun b hb' hg' => D.job_good B hb hg z (full hg') _ hb')
  let A := J.finish (done := fun b => gate → (Track.family R k X).Good node b)
    (fun b => finish (C.packed b)) fee (fun b hb' hg' => sound hg' _ (by
      rw [Test.Correct,C.packed_exact]; exact hb' hg'))
  let V := (A.adapt (guard' := True) id small le_rfl).price
    (budget.trans (Nat.le_mul_of_pos_left _ (by decide : 0 < 3)))
    (one.trans (Nat.le_mul_of_pos_left _ (by decide : 0 < 3)))
  exact ⟨V.body,V.visits,fun f => V.valid f trivial,fun f => V.localCost f trivial,
    fun f => V.requests f trivial,fun f => balance hk hm (V.fourth f trivial)⟩

end GI.LogSquared.Wide.Synchronized
end
