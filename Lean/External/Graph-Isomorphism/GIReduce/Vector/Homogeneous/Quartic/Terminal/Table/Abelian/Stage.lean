module

public import GIReduce.Vector.Homogeneous.Quartic.Terminal.Table.Abelian.Scale

@[expose] public section

/-!
# Pricing all calls in an abelian layer

For each parent pair the solver tries each target label once. The
continuation then runs on the whole parent matrix. Compactness of the
grid keeps this last call within the same induction hypothesis even
on arbitrary replies.
-/

namespace GI.Vector.Homogeneous.Terminal.Row.Abelian

open GI.Faithful GI.Tables GI.Tables.Fixed GI.ChiefStep

variable {G H : Type} [Group G] [Group H] {s k W n i c : ℕ}
    {R : Numbered k s G} {r : Rates} (S : Scope R H) (t : Tables.Input G) (hk : 1 ≤ k)
    {B U : Subgroup H} [B.Normal] [U.Normal] [DecidablePred (· ∈ B)]
    [IsMulCommutative (sectionGroup B U)] (f : Replies R r t) (T : Transversal B U)
    (next : Solver R r t U) (h : Label.Scale R r t W)
    (ih : Metered t f W i c next) (hm : T.reps.length ≤ t.measure R ^ 4)

include h ih hm

theorem advance {ρ : RightAction H (Fin n)} (p : OrbitLayer ρ U) (z : Cells H n)
    (hn : n ≤ t.measure R ^ 4) (hz : SmallCells s z) :
    let m := T.reps.length
    let visit := fun a u => p.abelian S r t hk T a z u (next T.action T.kernel)
    Query.Within (fun q => q.val.measure R) f (p.advance S visit)
      (bill W (p.count ^ 2 * (W ^ 33 + m * charge W m i c))) := by
  let m := T.reps.length
  let x := charge W m i c
  let visit := fun a u => p.abelian S r t hk T a z u (next T.action T.kernel)
  have hv (a : Fin p.count) (u : H) :
      Query.Within (fun q => q.val.measure R) f (visit a u) (bill W (W ^ 32 + m * x)) := by
    have hi := p.abelian_within S r t hk T a z u (next T.action T.kernel) f
      (q := bill W x) (Nat.pow_le_pow_left h.packet _) hz
      (fun y hy => ih T.action T.kernel y T.positive hm hy)
    have hu := pair h hn hm x
    exact Charges.raise hi hu.1 hu.2 le_rfl
  have ha := p.advance_within S visit f hv
  have hg := guard h (p.count_le.trans hn)
  apply Charges.raise ha _ _ le_rfl
  · apply Nat.mul_le_mul_left
    change _ + (W ^ 32 + m * x) ≤ _
    rw [← Nat.add_assoc]
    exact Nat.add_le_add_right (Size.add h.two hg le_rfl) _
  · exact Nat.mul_le_mul_left _ (Nat.add_le_add_right (Size.up h.two le_rfl (by decide : 32 ≤ 33)) _)

theorem stage (A : Factor s B U) (hc : 1 ≤ c) :
    Metered (K := B) t f W (i + 1) (c + T.reps.length ^ 3 * c) (fun ρ _ z =>
      let p := A.orbits ρ
      let visit := fun a u => p.abelian S r t hk T a z u (next T.action T.kernel)
      .charge (Factor.setup (t.measure R) * t.measure R ^ r.operation)
        ((p.advance S visit).bind (next p.action p.kernel))) := by
  intro n ρ hb z hpos hn hz
  let p := A.orbits ρ
  let visit := fun a u => p.abelian S r t hk T a z u (next T.action T.kernel)
  have ha := advance S t hk f T next h ih hm p z hn hz
  have small := p.advance_compact S visit f (fun a u =>
    p.abelian_compact S r t hk T a z u (next T.action T.kernel) f)
  have he := ih p.action p.kernel _ (p.count_pos hpos) (p.count_le.trans hn) small
  have step := Charges.bind (k := next p.action p.kernel) ha he
  have hu := charge_stage T.reps.length i h.two hpos p.count_le hc
  have fee : Factor.setup (t.measure R) * t.measure R ^ r.operation ≤ W ^ 33 :=
    Size.mul (Nat.pow_le_pow_left h.packet 32) (Size.one h.operation)
  exact Charges.raise (Charges.charge _ step)
    ((Nat.add_le_add_right fee _).trans hu) ((Nat.le_add_left _ _).trans hu) le_rfl

end GI.Vector.Homogeneous.Terminal.Row.Abelian
