module

public import GITheory.Auxiliary.SingleExponential.Components.Synchronization.Rows
public import GITheory.Auxiliary.SingleExponential.Components.Subfields.Pairs

@[expose] public section

/-!
# The comparison table on a level of the cover

All leaves in a row share a single correction. To divide two successful
target comparisons, take one inverse at their common destination. Pulling
it back to each leaf proves the source condition with the same correction
throughout the row. The movement condition keeps occurrences distinct.
-/

noncomputable section
set_option autoImplicit false

namespace GI.Auxiliary.SingleExponential.Components.Synchronization.Level

open GI.Auxiliary.Residue GI.Auxiliary.SingleExponential.Operators
open Ideals Aggregate

section Transport

variable {F G I Z Y : Type} [Field F] [Group G] {ρ : RightAction G I}
    {C : I → Type} [∀ i, Ring (C i)] [∀ i, Algebra F (C i)]
    {M : Motion F ρ C} {σ : RightAction G Z} {c : Z → I}
    {τ : RightAction G Y} {center : Y → I}
    (L : Level M σ c τ center) (D : Leaves M σ c)

def table : Table G Y := fun i j => {g | τ.act i g = j ∧ ∃ u, L.nodeTarget D i g u}

variable [∀ i, Finite (C i)]

theorem divide {i j : Y} {g h : G} {a : (C (center i))ˣ} {b : (C (center j))ˣ}
    (ha : L.nodeTarget D i g a) (hb : L.nodeTarget D j h b)
    (e : τ.act j h = τ.act i g) :
    ∃ u, L.nodeSource D i (g * h⁻¹) u := by
  let p := (L.step j h).trans (congrArg center e)
  let q := L.step (τ.act i g) h⁻¹
  obtain ⟨u, hu⟩ := M.exists_inverse p b
  rw [M.mul_end _ _ q] at hu
  refine ⟨M.mul (L.step i g) q a u, fun z hz => ?_⟩
  let t := σ.act z g
  let w := σ.act t h⁻¹
  have ht : t ∈ L.mem (τ.act i g) := L.act_mem _ _ _ hz
  have hw : w ∈ L.mem j := by
    have hh := L.act_mem (τ.act i g) h⁻¹ t ht
    rwa [← e, τ.act_inv] at hh
  have ew : σ.act w h = t := σ.inv_act t h
  have hw' : w ∈ L.mem (τ.act (τ.act i g) h⁻¹) := L.act_mem _ _ _ ht
  let ez := (L.fiber i z hz).symm
  let et := (L.fiber _ t ht).symm
  let ef := (L.fiber _ w hw').symm
  have he := congrArg (eqUnit (F := F) (C := C) (L.fiber j w hw).symm) hu
  rw [eqUnit_mul M _ et ef, eqUnit_unit] at he
  rw [eqUnit_mul M ez et ef]
  exact Subfields.target_div_target D (ha z hz) (hb w hw) ew he

theorem compatible : Compatible τ (L.table D) where
  moves _ _ _ h := h.1
  ternary := by
    rintro i j k t g h r ⟨eg, a, ha⟩ ⟨eh, b, hb⟩ ⟨er, v, hv⟩
    have e : τ.act i (g * h⁻¹) = j := by rw [τ.act_mul, eg, ← eh, τ.act_inv]
    refine ⟨by rw [τ.act_mul, e, er], ?_⟩
    obtain ⟨u, hu⟩ := L.divide D ha hb (eh.trans eg.symm)
    have post (y : Y) (hy : τ.act i (g * h⁻¹) = y) (v : (C (center y))ˣ)
        (hv : L.nodeTarget D y r v) : ∃ w, L.nodeTarget D i (g * h⁻¹ * r) w := by
      subst y
      exact ⟨_, L.nodeSource_target D hu hv⟩
    exact post _ e v hv

/-- Full label projection forces the identity targets and every source test. -/
theorem successful_of_full {l : List G} (all : Matches τ (L.table D) = Set.univ) :
    L.Successful D l := by
  have hit (i : Y) (g : G) : ∃ u, L.nodeTarget D i g u :=
    (show g ∈ Matches τ (L.table D) from all.symm ▸ Set.mem_univ g) i |>.2
  refine ⟨fun i g _ => ?_, fun i => hit i 1⟩
  obtain ⟨a, ha⟩ := hit i g
  obtain ⟨b, hb⟩ := hit (τ.act i g) 1
  simpa only [inv_one, mul_one] using L.divide D ha hb (τ.act_one _)

end Transport

theorem keep {F G W Y : Type} [Field F] [Group G] [Ring W] [Algebra F W] [Finite W]
    {P R : Family F G W} {x y : W} {d : Hand} (A : Demand P R x y d)
    {τ : RightAction G Y} {center : Y → (vertex P R d).Center}
    (L : Level (vertex P R d).motion A.action A.c τ center) :
    solutions P R x y ⊆ Matches τ (L.table A.rules) := by
  rintro g ⟨p, r, h⟩ i
  refine ⟨rfl, (vertex P R d).correction (center i) (allowed d h), fun z hz => ?_⟩
  rw [eqUnit_congr (F := F) (L.fiber i z hz).symm (fun k => (vertex P R d).correction k (allowed d h))]
  exact A.target h z

end GI.Auxiliary.SingleExponential.Components.Synchronization.Level
