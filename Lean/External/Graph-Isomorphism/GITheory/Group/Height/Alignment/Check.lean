module

public import GITheory.Group.Height.Alignment.Parameters

@[expose] public section

/-!
# Checking a proposed root parameter by point actions

The proposed lift has the specified top. Test the full root value
on its fiber, then the commutators of the source discrepancy with
the retained generators on all rows of its linked class.
-/

namespace GI.Height.Alignment

open GI.Faithful.Linked Subgroup
open scoped commutatorElement

variable {G Q I X : Type} [Group G] [Group Q] [DecidableEq I] [Fintype X] [DecidableEq X]

namespace Copies

variable (P : Projection G Q I X)

def stationary (i : I) (y : P.read.ker) : Bool :=
  decide (∀ z, P.owner z = i → P.value y.val z = z)

theorem stationary_iff (i : I) (y : P.read.ker) :
    stationary P i y = true ↔ rows P y i = 1 := by
  rw [stationary,decide_eq_true_eq,← P.patch_one,
    ← (patch P i).injective.eq_iff,patch_rows,map_one]
  exact ⟨fun h => Subtype.ext h,fun h => congrArg Subtype.val h⟩

variable (b : I → Bool) (l k : I → List P.top.ker)

def mainCheck (i : I) (y : P.read.ker) : Bool :=
  (keep (P := P) b l i).all fun x => stationary P i ⁅P.prior x,y⁆

def check (order : List I) (g : P.hull) (i : I) (a : G) (ha : P.top a = P.read g) : Bool :=
  let y := discrepancy P g a ha
  stationary P i y && order.all fun j =>
    !(sameClass P b l k order i j) || mainCheck P b l j y

end Copies

namespace Schedule

variable [Finite G] {P : Projection G Q I X} {Φ : ℝ} (s : Schedule P Φ)
    (b : I → Bool) (hb : ∀ i, b i = true ↔ Marked (P.original.Factor i) Φ)
    (l : I → List P.top.ker) (hl : ∀ i, listGroup (l i) = residual (s.level i) P.top.ker)
    (k : I → List P.top.ker) (hk : ∀ i, listGroup (k i) = P.original.null i)
    (order : List I) (ho : ∀ i, i ∈ order)

include hb hl

theorem mainCheck_iff (i : I) (y : P.read.ker) :
    Copies.mainCheck P b l i y = true ↔ mainMap (s.links.W i) (Copies.rows P y i) = 1 := by
  let r := (Pi.evalMonoidHom P.original.Factor i).comp (Copies.rows P)
  have he (x : P.top.ker) : r ⁅P.prior x,y⁆ =
      ⁅P.original.coordinate i x,Copies.rows P y i⁆ := by
    rw [map_commutatorElement]
    exact congrArg (fun t => ⁅t,Copies.rows P y i⁆) (Copies.prior P x i)
  obtain ⟨z,hz⟩ := QuotientGroup.mk'_surjective (P.original.null i) (Copies.rows P y i)
  have hz' : s.links.row i z = Copies.rows P y i := hz
  rw [Copies.mainCheck,List.all_eq_true,← hz']
  change _ ↔ z ∈ (s.links.main i).ker
  rw [s.links.main_list i _ (s.marked_image b hb l hl i)]
  refine forall_congr' fun x => forall_congr' fun _ => ?_
  erw [MonoidHom.mem_ker,map_commutatorElement,hz',Copies.stationary_iff]
  exact iff_of_eq (congrArg (· = 1) (he x))

include hk ho

theorem check_iff (g : P.hull) (i : I) (a : G) (ha : P.top a = P.read g) :
    Copies.check P b l k order g i a ha = true ↔ s.Valid g i a ha := by
  simp only [Copies.check,Bool.and_eq_true,List.all_eq_true,ho,forall_const,
    Copies.stationary_iff,Copies.discrepancy_root,Valid]
  apply and_congr_right'
  apply forall_congr'
  intro j
  rw [Bool.or_eq_true,Bool.not_eq_true',← Bool.not_eq_true,
    s.sameClass_iff b hb l hl k hk order ho,s.mainCheck_iff b hb l hl]
  exact or_iff_not_imp_left.trans (by simp)

theorem checked_parameters (g : P.hull) :
    g ∈ s.expanded ↔ ∀ i, ∃ (a : G) (ha : P.top a = P.read g),
      Copies.check P b l k order g i a ha = true := by
  simp only [s.check_iff b hb l hl k hk order ho,s.parameters]

end Schedule
end GI.Height.Alignment
