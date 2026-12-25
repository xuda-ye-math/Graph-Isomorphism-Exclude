module

public import GIReduce.Vector.Homogeneous.Enumeration.Orbits
public import GIReduce.Vector.Homogeneous.Enumeration.Translate
public import GIReduce.Vector.Homogeneous.Quartic.Terminal.Table.Abelian.Promote

@[expose] public section

/-!
# Installing the visible table solver

Both the raw table trace and the decoder are bounded by a fixed power
of the same table size and logarithmic parameter factor. In particular,
neither the bit budget nor the request count varies its exponent with d.
-/

namespace GI.Vector.Homogeneous.Terminal.Row.Enumeration

open GI.Faithful GI.Tables GI.Tables.Fixed GI.Bound

variable {G L : Type} [Group G] [Group L] {k s n d e b : ℕ}
    {μ : G →* L} {r : Rates} (M : Service d r e b)
    (R : Numbered k s G) (t : Tables.Input G)
    (hd : 5 ≤ d) (hk : d ≤ k) (hg : GammaHat d L) (hv : Visible μ t)

def rates (op a : ℕ) : Rates where
  operation := op
  auxiliary := ⟨0,0⟩
  localPrice := {
    work := ⟨a * (1 + (16 + 2 * op) + 1),a * (1 + (16 + 2 * op) + 1)⟩
    calls := ⟨a,a⟩
    bits := ⟨a,a⟩ }

theorem priced (hsmall : k ≤ d + s) (hn : t.measure R ≤ n) :
    Priced R (r := rates r.operation (outer r e b)) (d := d) (n := n)
      (Translate.Enumeration.apply (program M R t hd hk hg hv)) := by
  intro f
  let a := outer r e b
  let v := rates r.operation a
  have hW : 2 ≤ amount d a (t.measure R) :=
    ((by decide : 2 ≤ 16).trans ((t.min_measure R).trans
      (Nat.le_mul_of_pos_left _ (Scales.mk d).P_pos))).trans
      (Nat.le_self_pow (by unfold a outer exponent; omega) _)
  have he := Translate.Enumeration.within _ f
    (program_cost M R t hd hk hg hv _ hsmall) hW
  have hb : amount d a (t.measure R) ≤ v.localPrice.calls.eval (Scales.mk d).P n := by
    rw [amount,Nat.mul_pow]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hn _)
  apply Charges.raise he _ hb hb
  apply le_trans _ (v.localPrice.work.work_eval (sc := Scales.mk d)
    ((by decide : 2 ≤ 5).trans hd) n)
  change amount d a (t.measure R) ^ (1 + Translate.Enumeration.fee v + 1) ≤
    (Scales.mk d).P ^ (a * (1 + Translate.Enumeration.fee v + 1)) *
      n ^ (a * (1 + Translate.Enumeration.fee v + 1))
  rw [amount,← Nat.pow_mul,Nat.mul_pow]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hn _)

def bounded (hsmall : k ≤ d + s) (hn : t.measure R ≤ n) :
    Terminal.Enumeration.Match (rates r.operation (outer r e b)) d n R μ t where
  body := Translate.Enumeration.apply (program M R t hd hk hg hv)
  valid f hf := by
    rw [Translate.Enumeration.apply,Query.run_substitute]
    exact program_correct M R t hd hk hg hv _ fun w hw =>
      (Translate.Enumeration.exact _ f (program_safe M R t hd hk hg hv) hf w hw).1
  priced := priced M R t hd hk hg hv hsmall hn
  plain := Translate.Enumeration.plain _

def general : Terminal.Enumeration.MatchProvider (rates r.operation (outer r e b)) d := by
  intro G L _ _ k s n R μ t hd hk hg hv hn
  let q := bounded M (Relabel.presentation d R) t hd (Nat.le_add_right _ _) hg hv le_rfl hn
  refine ⟨Relabel.apply hk q.body,Relabel.valid hk q.body q.valid,
    Relabel.priced hk R q.body q.priced,?_⟩
  intro g w hw
  rw [Relabel.requests] at hw
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hw
  exact q.plain _ _ hz

end GI.Vector.Homogeneous.Terminal.Row.Enumeration
