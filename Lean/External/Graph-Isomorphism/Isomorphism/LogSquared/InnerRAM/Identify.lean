module

public import Isomorphism.LogSquared.InnerRAM.Chart

@[expose] public section

/-! # Faithful simple coordinates and generators above the denominator -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 4500

namespace GI.LogSquared.InnerRAM

open GI.LogSquared.QuotientChief GI.RAM.First.Atom GI.Tables
open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.First.Labels
open GI.Faithful GI.Vector.Affine GI.FiniteAlgebra GI.Service
open GI.RAM.First.Quartic.Inflation
open GI.Vector.Affine.Frame.Chief GI.RAM.Quartic
open scoped _root_.Classical



variable {m : ℕ} (c : Cover (Fin m)) [IsSimpleGroup c.denote]

def identify : (w c).G ≃* c.denote := (E c).simple.choose

def coord : c.group →* (w c).G := (identify c).symm.toMonoidHom.comp c.project

def generators : List (w c).G := (E c).gens

def upstairs : List c.group := (E c).gens.map (E c).lift

def augmented := upstairs c ++ c.relations

def basic (x : (w c).G) : c.group := (E c).lift x

theorem generated : listGroup (generators c) = ⊤ := (E c).generated

theorem onto : Function.Surjective (coord c) :=
  (identify c).symm.surjective.comp c.project_surjective

theorem kernel : (coord c).ker = c.denominator := by
  ext x
  rw [MonoidHom.mem_ker]
  change (identify c).symm (c.project x) = 1 ↔ _
  rw [MulEquiv.map_eq_one_iff,← MonoidHom.mem_ker,c.ker_project]

theorem basic_spec (x : (w c).G) : coord c (basic c x) = x := by
  have e : c.project (basic c x) = identify c x := (E c).simple.choose_spec x
  exact ((congrArg (identify c).symm e).trans ((identify c).symm_apply_apply x))

theorem images : (upstairs c).map (coord c) = generators c := by
  change ((generators c).map (basic c)).map _ = _
  rw [List.map_map,show coord c ∘ basic c = id from funext (basic_spec c),List.map_id]

theorem spans : listGroup (augmented c) = ⊤ := by
  rw [augmented,listGroup_append,c.denominator_generated,← kernel,
    ← Subgroup.comap_map_eq,← listGroup_map,images,generated,Subgroup.comap_top]

theorem paired : List.map (coord c) (augmented c) =
    generators c ++ c.relations.map (fun _ => 1) := by
  rw [augmented,List.map_append,images]
  congr 1
  apply List.map_congr_left
  intro g hg
  apply MonoidHom.mem_ker.mp
  rw [kernel,← c.denominator_generated]
  exact Subgroup.subset_closure hg

end GI.LogSquared.InnerRAM
end
