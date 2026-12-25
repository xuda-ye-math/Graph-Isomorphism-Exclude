module

public import GITheory.Table.Label.Intermediate

@[expose] public section

/-!
# Encoding a transitive row action by right cosets

Choose one row and a transporter from it to every row. Equality of
these transporter cosets is equality of rows. An auxiliary action can
serve as the active point domain if its kernel fixes all rows.
-/

namespace GI.Tables.Label.Orbit

open GI.Sift

variable {H : Type} [Group H] {n k : ℕ} (τ : RightAction H (Fin k))

theorem same_row (i : Fin k) (x y : H) :
    Same (τ.stabilizer i) x y ↔ τ.act i x = τ.act i y := by
  rw [Same,τ.mem_stabilizer,τ.act_mul,τ.act_eq_iff,inv_inv,eq_comm]

variable (l : List H) (i : Fin k)

def label (j : Fin k) := ((orbitReps τ i l).find? (fun x => decide (τ.act i x = j))).getD 1

def side : Side H (Fin k) := ⟨List.finRange k,label τ l i⟩

variable (hl : listGroup l = ⊤) (ht : ∀ j, ∃ g, τ.act i g = j)

include hl ht

theorem sends (j : Fin k) : τ.act i (label τ l i j) = j := by
  obtain ⟨g,rfl⟩ := ht j
  unfold label
  cases he : (orbitReps τ i l).find? (fun x => decide (τ.act i x = τ.act i g)) with
  | none =>
    obtain ⟨x,hx,he'⟩ := orbitReps_complete τ i l (hl.symm ▸ Subgroup.mem_top g)
    exact False.elim (List.find?_eq_none.mp he _ hx (decide_eq_true he'))
  | some y =>
    have hh := List.find?_some he
    exact of_decide_eq_true hh

theorem distinct : (side τ l i).Distinct (τ.stabilizer i) := by
  refine ⟨List.nodup_finRange _,?_⟩
  intro x y _ _ he
  have hh := (same_row τ i (label τ l i x) (label τ l i y)).mp he
  rwa [sends _ _ _ hl ht,sends _ _ _ hl ht] at hh

variable (T : Table H (Fin k)) (hc : Compatible τ T)

include hc in
theorem moves : Moves (side τ l i) (side τ l i) T (τ.stabilizer i) := by
  intro x y g _ _ hg
  apply (same_row τ i _ _).mpr
  rw [side,τ.act_mul,sends _ _ _ hl ht,sends _ _ _ hl ht]
  exact hc.moves hg

omit hl ht in
theorem common : (side τ l i).Common ⊤ := fun _ _ _ _ => Subgroup.mem_top _

omit hl ht in
include hc in
theorem match_eq : Match (side τ l i) (side τ l i) T = Matches τ T := by
  ext g
  constructor
  · intro hg x
    obtain ⟨y,_,hy⟩ := hg.1 x (List.mem_finRange x)
    rw [hc.moves hy]
    exact hy
  · intro hg
    refine ⟨fun x _ => ⟨_,List.mem_finRange _,hg x⟩,fun y _ => ?_⟩
    exact ⟨τ.act y g⁻¹,List.mem_finRange _,by simpa only [τ.inv_act] using hg (τ.act y g⁻¹)⟩

omit hl ht in
theorem kernel (ρ : RightAction H (Fin n)) (hk : ρ.toPerm.ker ≤ τ.toPerm.ker) :
    ρ.toPerm.ker ≤ τ.stabilizer i := by
  intro g hg
  rw [τ.mem_stabilizer,← τ.inv_toPerm_apply,MonoidHom.mem_ker.mp (hk hg),inv_one]
  rfl

omit hl ht in
theorem kernel_roster (a : Roster τ) : τ.toPerm.ker ≤ a.action.toPerm.ker := by
  intro g hg
  rw [MonoidHom.mem_ker,← inv_inj,inv_one]
  apply Equiv.ext
  intro x
  apply a.injective
  rw [a.action.inv_toPerm_apply,a.equivariant,← τ.inv_toPerm_apply,MonoidHom.mem_ker.mp hg,inv_one]
  rfl

end GI.Tables.Label.Orbit
