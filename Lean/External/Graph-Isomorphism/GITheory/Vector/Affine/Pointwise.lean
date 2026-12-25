module

public import GITheory.Vector.Affine.Complement

@[expose] public section

/-!
# Semisimplicity on a space of functions

The simple submodules in the single-coordinate copies already
span every map on a finite index set.
-/

namespace GI.Vector.Affine

open GI.FiniteAlgebra

variable {F G V I : Type*} [Field F] [Group G] [AddCommGroup V] [Module F V]
    (ρ : LinearRight F G V)

def pointwise (I : Type*) : LinearRight F G (I → V) where
  act g := {
    toFun u i := ρ.act g (u i)
    map_add' u v := funext fun i => map_add (ρ.act g) (u i) (v i)
    map_smul' c u := funext fun i => map_smul (ρ.act g) c (u i) }
  act_one u := funext fun i => ρ.act_one (u i)
  act_mul g h u := funext fun i => ρ.act_mul g h (u i)

theorem single_eq [DecidableEq I] (i : I) (g : G) (v : V) :
    (pointwise ρ I).act g ((LinearMap.single F (fun _ => V) i) v) =
      LinearMap.single F (fun _ => V) i (ρ.act g v) := by
  funext j
  change ρ.act g ((Pi.single i v : I → V) j) = (Pi.single i (ρ.act g v) : I → V) j
  by_cases he : j = i <;> simp [he]

variable {ρ} {J : Subgroup G}

theorem Semisimple.pointwise [Finite I] (h : Semisimple ρ J) :
    Semisimple (pointwise ρ I) J := by
  classical
  let _ := Fintype.ofFinite I
  intro T ht
  apply top_unique
  intro u _
  rw [← Finset.univ_sum_single u]
  apply Submodule.sum_mem
  intro i _
  let L := LinearMap.single F (fun _ => V) i
  have hi : Function.Injective L := by
    intro v w e
    have he := congrFun e i
    simpa [L] using he
  have hs : T.comap L = ⊤ := by
    apply h
    intro U hu
    have hin := hu.image (Affine.pointwise ρ I) L hi
      (fun g hg => ⟨g,hg,single_eq ρ i g⟩) (fun g hg => ⟨g,hg,single_eq ρ i g⟩)
    exact Submodule.map_le_iff_le_comap.mp (ht _ hin)
  exact Submodule.mem_comap.mp (hs.ge (show u i ∈ (⊤ : Submodule F V) from Submodule.mem_top))

theorem NoFixed.pointwise (h : NoFixed ρ J) : NoFixed (pointwise ρ I) J :=
  fun u hu => funext fun i => h (u i) (fun g hg => congrFun (hu g hg) i)

end GI.Vector.Affine
