module

public import GIReduce.Bound.Ordinary.TopPrincipal.Chief.Native
public import GIReduce.Bound.Ordinary.TopPrincipal.Decompose.Blocks

@[expose] public section

/-!
# The terminal native algebra is the full endomorphism ring

Its centralizer lies in the native scalars, by restriction of scalars
to the prime field. The usual matrix blocks then generate all operators.
-/

namespace GI.Vector.Affine.Frame.Chief

open Module GI.FiniteAlgebra GI.Vector.Coordinates.Decompose

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0} p P d} (C : N.Chief)

include C in
private theorem whole_centralizer :
    Subalgebra.centralizer N.powerBase.K
      (Algebra.adjoin N.powerBase.K (Set.range fun u : (⊤ : Subgroup N.G) =>
        N.powerBase.representation.act u.val) : Set (End N.powerBase.K N.V)) ≤ ⊥ := by
  rw [N.powerBase_simple C.simple C.positive]
  let he := N.commutant_field C.simple C.positive
  let _ := he.toField
  let K := (N.centralBase he).K
  let ρ := (N.centralBase he).representation
  intro x hx
  have hy : x.restrictScalars (ZMod p) ∈ N.action.intertwiners ⊤ := by
    apply (N.action.intertwines_iff _ _).mpr
    intro g hg
    have hm : ρ.act g ∈ Algebra.adjoin K (Set.range fun u : (⊤ : Subgroup N.G) =>
        ρ.act u.val) := Algebra.subset_adjoin ⟨⟨g,hg⟩,rfl⟩
    have h := (Subalgebra.mem_centralizer_iff K).mp hx _ hm
    exact LinearMap.ext fun v => LinearMap.congr_fun h v
  exact Algebra.mem_bot.mpr ⟨(⟨_,hy⟩ : N.action.intertwiners ⊤),LinearMap.ext fun _ => rfl⟩

theorem last_native : C.native (Fin.last C.n) = ⊤ := by
  obtain ⟨n,⟨e⟩⟩ := C.native_matrix (Fin.last C.n)
  let A := C.native (Fin.last C.n)
  let f := A.val.comp e.toAlgHom
  have hr : f.range = C.native (Fin.last C.n) := by
    apply le_antisymm
    · rintro _ ⟨a,rfl⟩
      exact (e a).property
    · intro a ha
      obtain ⟨b,hb⟩ := e.surjective ⟨a,ha⟩
      exact ⟨b,congrArg Subtype.val hb⟩
  have h := relative_generates f
  rw [relative_range,hr,native,C.last,bot_unique C.whole_centralizer,sup_bot_eq] at h
  rw [native,C.last]
  exact h

theorem last_rank :
    N.action.slotDegree (C.level (Fin.last C.n)).group = (finrank N.powerBase.K N.V)^2 := by
  rw [← C.native_rank,C.last_native,← Subalgebra.finrank_toSubmodule,
    Algebra.top_toSubmodule,finrank_top,finrank_linearMap,sq]

end GI.Vector.Affine.Frame.Chief
