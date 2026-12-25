module

public import GIReduce.Table.Fixed.Prefix.OrbitPrice
public import GIReduce.Table.Label.ActiveOrbit
public import GITheory.Table.Label.Pull

@[expose] public section

/-!
# Descending a row action and pulling back its restricted labels

Representative lifts need not be multiplicative. Their images in the
row permutation group are multiplicative since the projection kernel
acts trivially. A marking is then computed in the smaller group and
applied to the original table without changing any coset.
-/

namespace GI.Tables.Fixed.Projection

open GI.Tables.Label

variable {H P : Type} [Group H] [Group P] {d s b n m k u : ℕ}
    (D : Projection d s b H P) {B : Subgroup P}
    (τ : RightAction H (Fin k)) (hb : B.comap D.project ≤ τ.toPerm.ker)

include hb in
theorem act_eq (i : Fin k) {g h : H} (he : D.project g = D.project h) :
    τ.act i g = τ.act i h := by
  have hh : g * h⁻¹ ∈ B.comap D.project := by
    rw [Subgroup.mem_comap,map_mul,map_inv,he,mul_inv_cancel]
    exact B.one_mem
  have hu := (τ.ker_iff_fixed _).mp (hb hh) i
  rw [τ.act_mul] at hu
  have hh' := congrArg (fun x => τ.act x h) hu
  simpa only [← τ.act_mul, inv_mul_cancel, mul_one, mul_assoc] using hh'

def descendRows : RightAction P (Fin k) where
  act i g := τ.act i (D.lift g)
  act_one i := (D.act_eq τ hb i (g := D.lift 1) (h := 1)
    ((D.lift_exact _).trans (map_one D.project).symm)).trans (τ.act_one i)
  act_mul i g h := by
    rw [← τ.act_mul]
    exact D.act_eq τ hb i (by rw [map_mul,D.lift_exact,D.lift_exact,D.lift_exact])

theorem descend_act (i : Fin k) (g : H) : (D.descendRows τ hb).act i (D.project g) = τ.act i g :=
  D.act_eq τ hb i (D.lift_exact _)

theorem descend_ker : B ≤ (D.descendRows τ hb).toPerm.ker := by
  intro g hg
  obtain ⟨g,rfl⟩ := D.onto g
  apply ((D.descendRows τ hb).ker_iff_fixed _).mpr
  intro i
  rw [D.descend_act]
  exact (τ.ker_iff_fixed _).mp (hb hg) i

variable {ρ : RightAction P (Fin n)} {σ : RightAction P (Fin m)}
    {p : Layer ρ σ} {A : Finset (Fin n)} {i : Fin k}

def active (mode : Active p A d u) : Active (p.comap D.project) A d u :=
  match mode with
  | .standard (.listed ho) =>
    .standard (.listed (fun j => (p.local_order D.project j).trans (ho j)))
  | .standard (.natural hs) => .standard (.natural hs)
  | .letters short thin => .letters short thin
  | .mixed hy => .mixed (fun j => (hy j).imp_left fun h => (p.local_order D.project j).trans h)

def pullRestriction (z : Restriction (D.descendRows τ hb) i p A d u) :
    Restriction τ i (p.comap D.project) A d u where
  mode := D.active z.mode
  positive := z.positive
  stable := by
    apply preserves_of_act
    intro g hg x hx
    exact z.stable.act_mem hx (g := D.project g) ((D.descend_act τ hb i g).trans hg)
  detect := by
    intro g hg
    rw [ρ.comap D.project |>.mem_atPoints] at hg
    exact (D.descend_act τ hb i g).symm.trans
      (z.detect (x := D.project g) ((ρ.mem_atPoints A _).mpr hg))

end GI.Tables.Fixed.Projection
