module

public import GIReduce.Bound.LogSquared.Cyclic.Sweep
public import Isomorphism.First.Quartic.Projection.Cyclic.Model
public import GIMachine.First.Affine.Chart.Seed.Section

@[expose] public section

/-! # Lift a single prime layer in the given order -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.DigitRAM
open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.Tables.Fixed GI.LogSquared.Cyclic GI.FiniteAlgebra.Transport
open GI.RAM.First.Affine.Chart.Seed (Matches stages)
variable {α : Type} {Γ : Formula.Context α}
set_option maxRecDepth 3500
set_option maxHeartbeats 650000

namespace Basis
variable {d : ℕ} (J : TopBase d) (m p : ℕ)

def powers := J.cyclicLifts.map (· ^ m)
abbrev U := listGroup (powers J m)
abbrev lift := Service.fullList (U J m) (powers J m) rfl
abbrev perm := J.cover.group.subtype.comp (U J m).subtype

theorem list : (lift J m).map (U J m).subtype = powers J m :=
  Service.liftList_map _ _ _

abbrev π := (J.transition (m*p)).comp J.cover.project

theorem projected :
    (powers J m).map (π J m p) = Cyclic.powers J m p := by
  rw [powers,Cyclic.powers,List.map_map,List.map_map,List.map_map]
  apply List.map_congr_left
  intro g _
  dsimp only [Function.comp_apply]
  simp [π]

theorem image : (U J m).map (π J m p) = layer J m p := by
  rw [U,← listGroup_map,projected,Cyclic.span]

def project : U J m →* layer J m p :=
  ((π J m p).comp (U J m).subtype).codRestrict _ (fun g =>
    image J m p ▸ Subgroup.mem_map_of_mem (π J m p) g.property)

theorem lift_map :
    (lift J m).map (project J m p) = generators J m p := by
  apply (layer J m p).subtype_injective.list_map
  rw [List.map_map]
  change (lift J m).map ((π J m p) ∘ (U J m).subtype) = _
  rw [← List.map_map,list,projected]
  exact (Service.liftList_map _ _ (Cyclic.span J m p).le).symm

end Basis

end GI.LogSquared.DigitRAM
end
