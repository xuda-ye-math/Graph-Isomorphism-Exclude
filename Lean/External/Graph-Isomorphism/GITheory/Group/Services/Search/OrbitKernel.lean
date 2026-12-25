module

public import GITheory.Group.Services.Search.Image

@[expose] public section

/-!
# The kernel on the denominator orbits

Write B for the kernel of φ. Compute its orbits by breadth-first
search. The kernel K on those orbits contains B. For every point x,
the subgroup of K fixing x has the same image under φ as K.
-/

namespace GI.Service.Domain

open Subgroup

variable {G T X : Type*} [Group G] [Group T] (D : Domain G X) (φ : G →* T)

def orbitKernel :=
  (D.ρ.onBlocks _ (D.ρ.orbit_invariant φ.ker)).toPerm.ker

instance : (D.orbitKernel φ).Normal := by unfold orbitKernel; infer_instance

theorem orbitKernel_iff (g : G) :
    g ∈ D.orbitKernel φ ↔ ∀ x, ∃ b ∈ φ.ker, D.ρ.act (D.ρ.act x g) b = x :=
  RightAction.block_kernel _ _

theorem ker_le_orbitKernel : φ.ker ≤ D.orbitKernel φ := by
  intro g hg
  exact (D.orbitKernel_iff φ g).mpr fun x => ⟨g⁻¹,φ.ker.inv_mem hg,D.ρ.act_inv x g⟩

abbrev fixedKernel (x : X) : Subgroup G := D.orbitKernel φ ⊓ D.ρ.stabilizer x

theorem fixedKernel_image (x : X) :
    (φ.comp (D.fixedKernel φ x).subtype).range = (D.orbitKernel φ).map φ := by
  ext z
  constructor
  · rintro ⟨g,rfl⟩
    exact ⟨g.val,g.property.1,rfl⟩
  rintro ⟨g,hg,rfl⟩
  obtain ⟨b,hb,he⟩ := (D.orbitKernel_iff φ g).mp hg x
  have h : g * b ∈ D.ρ.stabilizer x := (D.ρ.act_mul x g b).trans he
  refine ⟨⟨g*b,(D.orbitKernel φ).mul_mem hg (D.ker_le_orbitKernel φ hb),h⟩,?_⟩
  change φ (g*b) = _
  rw [map_mul,MonoidHom.mem_ker.mp hb,mul_one]

theorem fixedKernel_subnormal (hr : φ.range.IsSubnormal) (x : X) :
    (φ.comp (D.fixedKernel φ x).subtype).range.IsSubnormal := by
  rw [D.fixedKernel_image]
  have hn := (inferInstance : (D.orbitKernel φ).Normal).map _ φ.rangeRestrict_surjective
  have hs := hn.isSubnormal.trans' hr
  rw [Subgroup.map_map] at hs
  exact hs

theorem fixedKernel_ne (h : ¬ D.orbitKernel φ ≤ φ.ker) (x : X) :
    (φ.comp (D.fixedKernel φ x).subtype).ker ≠ ⊤ := by
  intro he
  apply h
  intro g hg
  have hm : φ g ∈ (φ.comp (D.fixedKernel φ x).subtype).range :=
    (D.fixedKernel_image φ x).symm ▸ (show φ g ∈ (D.orbitKernel φ).map φ from
      mem_map_of_mem φ hg)
  obtain ⟨a,ha⟩ := hm
  rw [MonoidHom.mem_ker,← ha]
  exact MonoidHom.mem_ker.mp (he.symm ▸ mem_top a)

variable [Fintype X] [DecidableEq X] (t : List G)

def orbitTable := D.points.flatMap fun x =>
  (Sift.orbitReps D.ρ x t).map fun g => (x,D.ρ.act x g)

theorem orbitTable_iff (x y : X) :
    (x,y) ∈ D.orbitTable t ↔ D.ρ.orbitPartition (listGroup t) x y := by
  rw [orbitTable,List.mem_flatMap]
  constructor
  · rintro ⟨z,_,hz⟩
    obtain ⟨g,hg,he⟩ := List.mem_map.mp hz
    rw [Prod.mk.injEq] at he
    exact ⟨g,Sift.orbitReps_inside _ _ _ _ hg,he.1 ▸ he.2⟩
  rintro ⟨g,hg,rfl⟩
  obtain ⟨a,ha,he⟩ := Sift.orbitReps_complete D.ρ x t hg
  exact ⟨x,D.covers x,List.mem_map.mpr ⟨a,ha,Prod.ext rfl he⟩⟩

theorem orbitTable_length : (D.orbitTable t).length ≤ (Fintype.card X)^2 := by
  let f := fun x => (Sift.orbitReps D.ρ x t).map fun g => (x,D.ρ.act x g)
  have hl (l : List X) : (l.flatMap f).length ≤ l.length * Fintype.card X := by
    induction l with
    | nil => simp
    | cons x l ih =>
      rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul,Nat.add_comm]
      exact Nat.add_le_add ih (by rw [show f x = _ from rfl,List.length_map]; exact Sift.orbitReps_length _ _ _)
  rw [pow_two,← D.length]
  exact (hl D.points).trans (by rw [D.length])

def orbits (ht : listGroup t = φ.ker) : Partition D :=
  let R := D.orbitTable t
  ⟨D.ρ.orbitPartition φ.ker,fun x y => decidable_of_iff ((x,y) ∈ R)
    ((D.orbitTable_iff t x y).trans (by rw [ht])),D.ρ.orbit_invariant φ.ker⟩

end GI.Service.Domain
