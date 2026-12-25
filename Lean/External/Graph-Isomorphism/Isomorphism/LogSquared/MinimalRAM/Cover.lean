module

public import Isomorphism.LogSquared.MinimalRAM.Block

@[expose] public section

/-! # Presenting the simple factor without giving it an auxiliary action -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 4500

namespace GI.LogSquared.MinimalRAM

open GI.LogSquared.QuotientChief GI.RAM.First.Atom GI.Tables GI.ChiefStep
open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.First.Labels
open GI.Faithful GI.Vector.Affine GI.FiniteAlgebra GI.Service
open GI.RAM.First.Quartic.Inflation
open GI.Vector.Affine.Frame.Chief GI.RAM.Quartic
open scoped _root_.Classical



namespace Block

variable {G T : Type} [Group G] [Group T] {m : ℕ} (D : Block G T m)

abbrev S := D.H.map D.q

def ep : D.X →* D.S := (D.q.subgroupMap D.H).comp D.pack.symm.toMonoidHom

theorem onto : Function.Surjective D.ep :=
  (D.q.subgroupMap_surjective D.H).comp D.pack.symm.surjective

theorem ep_val (x : D.X) : (D.ep x).val = D.q (D.unpack x) := rfl

theorem low : listGroup (D.r.map D.lift) = D.ep.ker := by
  have le : listGroup D.r ≤ D.H := D.kernel.trans_le D.saturated
  have t : (listGroup (D.r.map D.lift)).map D.unpack = D.q.ker := by
    rw [← listGroup_map,D.lift_list le,D.kernel]
  ext x
  have a : x ∈ listGroup (D.r.map D.lift) ↔
      D.unpack x ∈ (listGroup (D.r.map D.lift)).map D.unpack := by
    refine ⟨fun h => ⟨x,h,rfl⟩,?_⟩
    rintro ⟨y,hy,e⟩
    exact D.inject e ▸ hy
  rw [a,t,MonoidHom.mem_ker,MonoidHom.mem_ker,← D.ep_val]
  exact ⟨fun e => Subtype.ext e,fun e => congrArg Subtype.val e⟩

def cover : Cover (Fin m) where
  group := D.X
  generators := D.s.map D.lift
  generated := D.generates
  denominator := D.ep.ker
  normal := inferInstance
  relations := D.r.map D.lift
  denominator_generated := D.low

def iso : D.cover.denote ≃* D.S :=
  QuotientGroup.quotientKerEquivOfSurjective D.ep D.onto

instance simple_cover : IsSimpleGroup D.cover.denote := D.iso.isSimpleGroup

def read : D.cover.denote →* T := D.S.subtype.comp D.iso.toMonoidHom

theorem read_inj : Function.Injective D.read := D.S.subtype_injective.comp D.iso.injective

@[simp] theorem read_project (x : D.X) : D.read (D.cover.project x) = D.q (D.unpack x) :=
  rfl

end Block

end GI.LogSquared.MinimalRAM
end
