module

public import GITheory.Auxiliary.SingleExponential.Components.Synchronization.SmallRoot.Pencil.Extension
public import GITheory.Auxiliary.SingleExponential.Components.Synchronization.SmallRoot.Pencil.Descend

@[expose] public section

/-!
# Passing all occurrences of the same center
-/

noncomputable section
set_option autoImplicit false

namespace GI.Auxiliary.SingleExponential.Components.Synchronization.SmallRoot.Pencil

open GI.Auxiliary.SingleExponential.Operators GI.Position.Batches
open Ideals Module
open GI.Auxiliary.Residue GI.FiniteAlgebra


variable {F G I : Type} [Field F] [Group G] {ρ : RightAction G I}
    {C : I → Type} [∀ i, Ring (C i)] [∀ i, Algebra F (C i)]
    {M : Motion F ρ C} {b i j k : I} {g h : G}
variable {m : ℕ} {α : RightAction G (Fin m)} {o : Fin m} {t : Fin m → G}
    {L : Place M b α o t}
variable {K D : Type} [Field K] [Algebra K (C b)] [AddCommGroup D]
    [Module K D] [Module F D]
    {R : Rule K (α.stabilizer o) D (C b) (C b)}

namespace Extension

variable (E : Extension L R)

def Consistent (X : Fin m → D →ₗ[K] C b) : Prop :=
  ∀ {i} (p q : Occurrence ρ b t i), E.relabel p q (X p.idx) = X q.idx

variable {w : D} {hw : ∀ g, R.action.act g w = w}
    {Q : Question (R.anchor w hw)}
variable {X Y : Fin m → D →ₗ[K] C b}

theorem at_other [Finite F] [∀ i, Finite (C i)] [∀ i, IsSimpleRing (C i)]
    (h : Natural Q) (hx : E.Consistent X) (hy : E.Consistent Y)
    (p q : Occurrence ρ b t i) (e : ρ.act i g = j) (u : (C i)ˣ)
    (ok : Accepted L Q X Y p e u) : Accepted L Q X Y q e u := by
  obtain ⟨s,a,v⟩ := ok
  obtain ⟨s',a'⟩ := L.forward q e u
  refine ⟨s',a',(test_moved Q _ _ _ _).mpr ?_⟩
  have good := (E.preserves (L.next p e) (L.next q e) h).same
    ((test_moved Q _ _ _ _).mp v)
  rw [← E.move_chart p q hw _ a a',hx p q] at good
  have ey := hy (L.next p e) (L.next q e)
  change E.relabel _ _ (Y (α.act p.idx g)) = _ at ey
  rw [ey] at good
  exact good

variable [Algebra F K] [IsScalarTower F K (C b)]

theorem covariant [Finite F] [∀ i, Finite (C i)] [∀ i, IsSimpleRing (C i)]
    (h : Natural Q) (hx : E.Consistent X) (hy : E.Consistent Y) :
    Covariant L Q X Y where
  central u x e := by
    obtain ⟨r,rfl⟩ := (E.center x).mp e
    exact (Q.D (X u)).algebraMap_mem r
  change p q x e := by
    rw [mem_algebra] at e ⊢
    have w := (E.preserves p q h).kernel e
    rw [hx p q,rebase_pull] at w
    exact w
  source p q := E.at_other h hx hx p q
  target p q := E.at_other h hx hy p q _

end Extension

end GI.Auxiliary.SingleExponential.Components.Synchronization.SmallRoot.Pencil
