module

public import Isomorphism.LogSquared.MinimalRAM.Transform

@[expose] public section

/-! # Recovering a single conjugating component on a promised branch -/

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

variable (f : G →* G) (h : D.Stable f)

def component := D.unpack (InnerRAM.representative (D.arrow f h))

theorem belongs : D.q (D.component f h) ∈ D.S :=
  (D.iso (D.cover.project (InnerRAM.representative (D.arrow f h)))).property

def Realized (a : T) := ∀ x ∈ D.H, D.q (f x) = a⁻¹ * D.q x * a

theorem real_safe {a : T} (ha : a ∈ D.S) (hf : D.Realized f a) : D.Safe f := by
  rintro _ ⟨x,hx,rfl⟩
  have e : D.q (f x) ∈ D.S := by
    rw [hf _ hx]
    exact D.S.mul_mem (D.S.mul_mem (D.S.inv_mem ha) ⟨_,hx,rfl⟩) ha
  exact (show D.S.comap D.q ≤ D.H from (Subgroup.comap_map_eq_self D.saturated).le) e

theorem implements {a : T} (ha : a ∈ D.S) (hf : D.Realized f a) :
    InnerRAM.Implements (D.arrow f h) (D.iso.symm ⟨a,ha⟩) := by
  have hs := D.real_safe f ha hf
  intro x
  obtain ⟨(y : D.X),rfl⟩ := D.cover.project_surjective x
  apply D.read_inj
  change D.read (D.cover.project (D.move f y)) = _
  have hv : D.read (D.iso.symm ⟨a,ha⟩) = a :=
    congrArg Subtype.val (D.iso.apply_symm_apply ⟨a,ha⟩)
  rw [D.read_project,D.unpack_move,use,ite_eq_left hs,map_mul,map_mul,map_inv,hv,D.read_project]
  exact hf _ (D.pack.symm y).property

theorem correct {a : T} (ha : a ∈ D.S) (hf : D.Realized f a) :
    D.Realized f (D.q (D.component f h)) := by
  have hi := (InnerRAM.succeeds _).mpr ⟨_,D.implements f h ha hf⟩
  have hs := D.real_safe f ha hf
  intro x hx
  have e := congrArg D.read (InnerRAM.genuine _ hi (D.cover.project (D.lift x)))
  change D.read (D.cover.project (D.move f (D.lift x))) = _ at e
  rw [D.read_project,D.unpack_move,use,ite_eq_left hs,map_mul,map_mul,map_inv,D.read_project,
    D.from_lift hx] at e
  exact e

end Block

end GI.LogSquared.MinimalRAM
end
