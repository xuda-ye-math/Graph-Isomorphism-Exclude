module

public import GITheory.Abelian.Preliminary.Projections

@[expose] public section

/-!
# Exact meaning of the two successive direct tests

The first intersection is taken on the enlarged action image. It is
pulled back within the second coset. The second intersection is taken
on the residual image and is again pulled back within its right side.
The resulting right side admits precisely the original partners modulo
the product of the centers, even on a chart with invisible generators.
-/

namespace GI.Abelian.Preliminary

open Subgroup

variable {H G P U : Type*} [Group H] [Group G] [Group P] [Group U]

def Presents (q : H →* G) (f : H →* P) (t : G →* U) : Prop :=
  ∀ x y, f x = f y ↔ t (q x) = t (q y)

theorem presents_iff (q : H →* G) (f : H →* P) (t : G →* U) :
    Presents q f t ↔ f.ker = t.ker.comap q := by
  constructor
  · intro h
    ext x
    simpa only [MonoidHom.mem_ker,Subgroup.mem_comap,map_one] using h x 1
  intro h x y
  rw [quotient_agree,quotient_agree t,h,mem_comap,map_mul,map_inv]

theorem Presents.partner {q : H →* G} {f : H →* P} {t : G →* U}
    (a : Presents q f t) (S : Set H) (x : H) :
    f x ∈ f '' S ↔ t (q x) ∈ t '' (q '' S) := by
  rw [Set.image_image]
  exact exists_congr fun y => and_congr Iff.rfl (a y x)

namespace Direct

variable {Q I : Type*} [Group Q] {K : I → Type} [∀ i, Group (K i)]
    (π : G →* Q) (e : π.ker ≃* (∀ i, K i)) (A : Subgroup G)
    (E : ∀ i, Subgroup (K i)) [∀ i, (E i).Normal]
    [(product π e E).Normal] [∀ i, Finite (K i)]
    (m : Moves π e) (h : ∀ i, Heavy.Accept (E i))

theorem full_joint : (joint π e E).ker ≤ expansion π e A E m h := by
  intro x hx
  rw [joint_ker] at hx
  let y : π.ker := ⟨x,hx.1⟩
  apply (expanded_kernel π e A E y).mpr
  intro i
  refine ⟨1,fun j _ => ?_⟩
  rw [map_one,eq_comm,central_iff]
  exact (coordinate_central π e E y).mp hx.2 j

theorem first_filter (q : H →* G) (f : H →* P)
    (hf : Presents q f (joint π e E)) (x : H) :
    f x ∈ f '' (q ⁻¹' (expansion π e A E m h : Set G)) ↔
    q x ∈ expanded π e A E := by
  constructor
  · rintro ⟨y,hy,he⟩
    have ha : q x * (q y)⁻¹ ∈ expansion π e A E m h :=
      full_joint π e A E m h ((quotient_agree _ _ _).mp ((hf _ _).mp he.symm))
    change q x ∈ expansion π e A E m h
    simpa only [inv_mul_cancel_right] using
      (expansion π e A E m h).mul_mem ha (show q y ∈ expansion π e A E m h from hy)
  intro hx
  exact ⟨x,hx,rfl⟩

omit [∀ i, Finite (K i)] [∀ i, (E i).Normal] in
theorem last_filter (q : H →* G) (g : H →* P)
    (hg : Presents q g (residualMap π e E)) (S : Set H) (hs : q '' S = (A : Set G))
    (x : H) : g x ∈ g '' S ↔ q x ∈ saturated π e A E := by
  rw [hg.partner,hs,saturated_iff]
  rfl

variable [Finite I] [(product π e (centers E)).Normal]

theorem stages {W : Type*} [Group W] (q : H →* G) (f : H →* P) (g : H →* U)
    (z : H →* W) (hf : Presents q f (joint π e E))
    (hg : Presents q g (residualMap π e E)) (hz : Presents q z (residualMap π e (centers E)))
    (S T : Set H) (hs : q '' S = (A : Set G)) (ha : Covers π e A)
    (equiv : ∀ i j, Nonempty (K i ≃* K j)) :
    (T ∩ f ⁻¹' (f '' (q ⁻¹' (expansion π e A E m h : Set G)))) ∩ g ⁻¹' (g '' S) =
      T ∩ z ⁻¹' (z '' S) := by
  ext x
  rw [Set.mem_inter_iff,Set.mem_inter_iff,Set.mem_inter_iff,
    Set.mem_preimage,Set.mem_preimage,Set.mem_preimage,
    first_filter π e A E m h q f hf,last_filter π e A E q g hg S hs,
    last_filter π e A (centers E) q z hz S hs,and_assoc,
    ← Set.mem_inter_iff,restore π e A E ha h equiv]

end Direct

end GI.Abelian.Preliminary
