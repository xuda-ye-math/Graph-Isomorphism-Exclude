module

public import GIE.Directions.Move
public import GITheory.Group.Services.FactorList
public import GIMachine.First.Affine.Chart.Seed.Stages

@[expose] public section

/-! # Enumerating a certified orbit of distinct linear forms -/

noncomputable section
namespace GIE.Directions

set_option maxHeartbeats 950000
set_option maxRecDepth 4800
set_option exponentiation.threshold 4096
open GI GI.FiniteAlgebra GI.Vector.Coordinates Module
open GI.LogSquared.Wide.Wire.LeafPlay GI.Vector.Affine GI.Vector.Affine.Frame.Chief
attribute [local instance] GI.Vector.Affine.Frame.FourthPower.spaceGroup
  GI.Vector.Affine.Frame.FourthPower.spaceModule
open scoped Classical

open scoped Root
open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.Quartic
open GI.RAM.First.Quartic.Inflation.Affine GI.RAM.First.Labels
open GI.LogSquared GI.LogSquared.Wide.Wire.CoordinatePlay
open GI.LogSquared.Coordinates.Native
open GIE.Positions
variable {α : Type} {Γ : Context α} {x : α → Root}

open GI.Sift GIE.Machine

def search (z : Root) (m : ℕ) := stages (dual z) (seed z) z.N.gens m

theorem fits (z : Root) {m : ℕ} (H : Subgroup z.N.G)
    (size : H.index ≤ m) (fixes : ∀ g ∈ H, ∀ v, seed z (z.N.action.act g v) = seed z v) :
    (search z m).length ≤ m := by
  let f := fun x : z.N.G ⧸ H => atPoint z x.out⁻¹
  rw [search,← reached_card]
  refine (reached_bound _ _ _ f ?_ m).trans size
  intro g _
  let y : z.N.G ⧸ H := ↑g⁻¹
  refine ⟨y,?_⟩
  have e : y.out⁻¹ * g⁻¹ ∈ H := (QuotientGroup.eq).mp (Quotient.out_eq' y)
  have a : (dual z).act (seed z) (y.out⁻¹ * g⁻¹) = seed z := by
    ext v
    exact fixes _ (H.inv_mem e) v
  change (dual z).act (seed z) y.out⁻¹ = _
  exact (show (dual z).act (seed z) y.out⁻¹ =
      (dual z).act ((dual z).act (seed z) (y.out⁻¹ * g⁻¹)) g by
    rw [← RightAction.act_mul, inv_mul_cancel_right]).trans (by rw [a])

structure Deck where
  root : Root
  cap : ℕ
  short : (search root cap).length ≤ cap

namespace Deck

variable (u : Deck)

abbrev reps := search u.root u.cap
abbrev count := u.reps.length
abbrev Index := Fin u.count
abbrev r (i : u.Index) := u.reps.get i
abbrev form (i : u.Index) := atPoint u.root (u.r i)

theorem covers (g : u.root.N.G) : ∃ j, u.form j = atPoint u.root g := by
  have h : atPoint u.root g ∈ reached (dual u.root) (seed u.root) u.root.N.gens u.cap := by
    by_contra h
    have m : g ∈ listGroup u.root.N.gens := u.root.N.generated.symm ▸ Subgroup.mem_top _
    have a := strict_growth (dual u.root) (seed u.root) u.root.N.gens m u.cap h
    rw [reached_card] at a
    exact a.not_ge u.short
  obtain ⟨w,hw,e⟩ := (mem_reached _ _ _).mp h
  obtain ⟨j,rfl⟩ := List.mem_iff_get.mp hw
  exact ⟨j,e⟩

theorem injective : Function.Injective u.form := by
  intro i j e
  have n : (u.reps.map (atPoint u.root)).Nodup := stages_nodup _ _ _ _
  apply Fin.ext
  exact congrArg (@Fin.val (u.reps.map (atPoint u.root)).length) (n.get_inj_iff.mp (show
    (u.reps.map (atPoint u.root)).get (i.cast (List.length_map _).symm) =
    (u.reps.map (atPoint u.root)).get (j.cast (List.length_map _).symm) from by
      simp only [List.get_eq_getElem, List.getElem_map, Fin.val_cast]; exact e))

def step (i : u.Index) (g : u.root.N.G) := first (u.covers (u.r i * g))

theorem at_step (i : u.Index) (g : u.root.N.G) :
    u.form (u.step i g) = (dual u.root).act (u.form i) g :=
  (first_hit (u.covers (u.r i * g))).trans ((dual u.root).act_mul _ _ _)

def action : RightAction u.root.N.G u.Index where
  act := u.step
  act_one i := u.injective (by rw [at_step,RightAction.act_one])
  act_mul i g h := u.injective (by rw [at_step,at_step,at_step,RightAction.act_mul])

end Deck

end GIE.Directions
