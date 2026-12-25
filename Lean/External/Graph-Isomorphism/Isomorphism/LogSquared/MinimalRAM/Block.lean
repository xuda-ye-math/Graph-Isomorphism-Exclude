module

public import Isomorphism.LogSquared.InnerRAM.Program

@[expose] public section

/-! # A simple factor on the points of the original permutation cover -/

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



structure Block (G T : Type) [Group G] [Group T] (m : ℕ) where
  act : G →* Perm m
  faithful : Function.Injective act
  q : G →* T
  s : List G
  r : List G
  kernel : listGroup r = q.ker
  saturated : q.ker ≤ listGroup s
  [simple : IsSimpleGroup ((listGroup s).map q)]

attribute [instance] Block.simple

namespace Block

variable {G T : Type} [Group G] [Group T] {m : ℕ} (D : Block G T m)

abbrev H := listGroup D.s
abbrev tick := D.act.comp D.H.subtype
abbrev X := D.tick.range

def pack : D.H ≃* D.X :=
  MonoidHom.ofInjective (f := D.tick) (D.faithful.comp D.H.subtype_injective)

def unpack : D.X →* G := D.H.subtype.comp D.pack.symm.toMonoidHom

@[simp] theorem unpack_pack (x : D.H) : D.unpack (D.pack x) = x.val := by
  simp [unpack]

theorem table (x : D.X) : D.act (D.unpack x) = x.val := by
  exact congrArg Subtype.val (D.pack.apply_symm_apply x)

theorem inject : Function.Injective D.unpack :=
  D.H.subtype_injective.comp D.pack.symm.injective

def lift (g : G) : D.X := if h : g ∈ D.H then D.pack ⟨g,h⟩ else 1

theorem from_lift {g : G} (h : g ∈ D.H) : D.unpack (D.lift g) = g := by
  rw [lift,dite_eq_left h,unpack_pack]

theorem lift_list {l : List G} (h : listGroup l ≤ D.H) :
    (l.map D.lift).map D.unpack = l := by
  rw [List.map_map]
  exact (List.map_congr_left (g := id) fun g hg =>
    D.from_lift (h (Subgroup.subset_closure hg))).trans (List.map_id _)

theorem generates : listGroup (D.s.map D.lift) = ⊤ := by
  have t : (listGroup (D.s.map D.lift)).map D.unpack = D.H := by
    rw [← listGroup_map,D.lift_list (l := D.s) le_rfl]
  apply top_unique
  intro x _
  have hx : D.unpack x ∈ (listGroup (D.s.map D.lift)).map D.unpack := by
    rw [t]
    exact (D.pack.symm x).property
  obtain ⟨y,hy,h⟩ := hx
  exact D.inject h ▸ hy

end Block

end GI.LogSquared.MinimalRAM
end
