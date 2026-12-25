module

public import GITheory.Auxiliary.SingleExponential.Components.Synchronization.Batch.Projected
public import GITheory.Auxiliary.SingleExponential.Components.Synchronization.Bridge.Demand
public import GITheory.Auxiliary.SingleExponential.Components.Synchronization.Arrows.Convert

@[expose] public section

/-!
# The relaxed demand on the arrow indices

A leaf family can be pulled back along an equivariant map of index sets and its
kernels enlarged, provided the larger algebras are proper, contain the units of
the old kernels and are conjugated by the old reference witnesses. The source
and target cosets only grow. For a linear demand the arrow conversion supplies
such an enlargement on the arrow indices, whose kernels are the projected
algebras of the arrows read in the original corners. The result is again a
linear demand of the same corner dimension which retains every genuine source
and target comparison.
-/

noncomputable section
set_option autoImplicit false

namespace GI.Auxiliary.SingleExponential.Components.Synchronization

open GI.Auxiliary.Residue GI.Auxiliary.SingleExponential.Operators
open GI.Auxiliary.SingleExponential.Components
open GI.FiniteAlgebra GI.Position.Batches Bridge Matrix MulOpposite Module
open Ideals Aggregate

section Enlarge

variable {F : Type*} [Field F] {G I Z O : Type*} [Group G] {ρ : RightAction G I}
    {C : I → Type*} [∀ i, Ring (C i)] [∀ i, Algebra F (C i)] {M : Motion F ρ C}
    {σ : RightAction G Z} {c : Z → I}

/-- Larger kernels for a leaf family pulled back along an equivariant map. -/
structure Enlargement (D : Leaves M σ c) (τ : RightAction G O) (f : O → Z) where
  equiv : ∀ o g, f (τ.act o g) = σ.act (f o) g
  K : ∀ o, Subalgebra F (C (c (f o)))
  proper : ∀ o, K o ≠ ⊤
  unit : ∀ o (k : (C (c (f o)))ˣ), k.val ∈ D.K (f o) → k.val ∈ K o
  normal : ∀ o g (x : C (c (f (τ.act o g)))), x ∈ K (τ.act o g) ↔
    (D.U (f o) g).val *
      M.pull (show ρ.act (c (f o)) g = c (f (τ.act o g)) by rw [equiv o g, D.equivariance]) x *
        ((D.U (f o) g)⁻¹).val ∈ K o

namespace Enlargement

variable {D : Leaves M σ c} {τ : RightAction G O} {f : O → Z} (E : Enlargement D τ f)

/-- The pulled back leaf family with the larger kernels. -/
def leaves : Leaves M τ (fun o => c (f o)) where
  equivariance o g := by rw [E.equiv o g, D.equivariance]
  K := E.K
  proper := E.proper
  U o g := D.U (f o) g
  V o := D.V (f o)
  identity o := E.unit o _ (D.identity (f o))
  product o g h := E.unit o _ (product_transport D (f o) g h _ (E.equiv o g) _ _)
  normal := E.normal

theorem leaves_S {o : O} {g : G} {u : (C (c (f o)))ˣ} (hu : u ∈ D.S (f o) g) :
    u ∈ E.leaves.S o g :=
  E.unit o _ hu

theorem leaves_T {o : O} {g : G} {u : (C (c (f o)))ˣ} (hu : u ∈ D.T (f o) g) :
    u ∈ E.leaves.T o g := by
  obtain ⟨a, ha, rfl⟩ := hu
  exact ⟨a, E.leaves_S ha, target_transport D (f o) g a _ (E.equiv o g) _⟩

end Enlargement

end Enlarge

section DemandEnlarge

variable {F G W : Type} [Field F] [Group G] [Ring W] [Algebra F W] [Finite W]
    {P R : Family F G W} {x y : W} {d : Hand}

/-- A demand on new indices with enlarged kernels. -/
def relaxDemand (A : Demand P R x y d) {n : ℕ} (pos : 0 < n) (τ : RightAction G (Fin n))
    (trans : ∀ i j, ∃ g, τ.act i g = j) (f : Fin n → A.Index)
    (E : Enlargement A.rules τ f) : Demand P R x y d where
  n := n
  pos := pos
  action := τ
  trans := trans
  c := fun i => A.c (f i)
  rules := E.leaves
  source h i := E.leaves_S (A.source h (f i))
  target h i := E.leaves_T (A.target h (f i))

theorem relaxDemand_size (A : Demand P R x y d) {n : ℕ} (pos : 0 < n)
    (τ : RightAction G (Fin n)) (trans : ∀ i j, ∃ g, τ.act i g = j) (f : Fin n → A.Index)
    (E : Enlargement A.rules τ f) : (relaxDemand A pos τ trans f E).size = A.size :=
  A.common _

end DemandEnlarge

section ArrowModel

variable {F G I Z : Type} [Field F] [Finite F] [Group G] {ρ : RightAction G I}
    {C : I → Type} [∀ i, Ring (C i)] [∀ i, Algebra F (C i)] [∀ i, Finite (C i)]
    [∀ i, IsSimpleRing (C i)] (M : Motion F ρ C) {σ : RightAction G Z} {c : Z → I}
    (D : Leaves M σ c) (hlin : ∀ z, Subalgebra.center F (C (c z)) ≤ D.K z)
    (htrans : ∀ z w, ∃ g, σ.act z g = w) [DecidableEq Z]
    (S : ArrowSystem (centerData M) (linearLeaves M D hlin htrans))

/-- A central element is a scalar of the center field in the coordinates of the model. -/
theorem corner_central (i : I) {x : C i} (hx : ∀ y, y * x = x * y) :
    ∃ k : (centerData M).K i,
      corner M i x = algebraMap ((centerData M).K i) ((centerData M).CornerRing i) k := by
  have h : cφ F C i x ∈ Set.range (scalar (Fin (cq F C i))) := by
    refine mem_range_scalar_iff_commute_single'.mpr fun a b => ?_
    have hc : Commute ((cφ F C i).symm (single a b 1)) x := hx _
    have hm := hc.map (cφ F C i)
    rwa [AlgEquiv.apply_symm_apply] at hm
  obtain ⟨k, hk⟩ := h
  refine ⟨k, row_ext fun (v : Fin (cq F C i) → CK F C i) => ?_⟩
  have h1 : (corner M i x).unop v = v ᵥ* cφ F C i x := rfl
  exact h1.trans ((congrArg (v ᵥ* ·) hk.symm).trans (rowRing_scalar k v))

/-- The projected algebra of an arrow, read in the original algebra. -/
def arrowAlg (o : S.O) : Subalgebra F (C (c (S.child o))) :=
  (S.projAlg o).comap (corner M (c (S.child o))).toAlgHom

theorem mem_arrowAlg {o : S.O} {x : C (c (S.child o))} :
    x ∈ arrowAlg M D hlin htrans S o ↔ corner M (c (S.child o)) x ∈ S.projAlg o := Iff.rfl

theorem arrowAlg_ne_top (o : S.O) : arrowAlg M D hlin htrans S o ≠ ⊤ := fun h =>
  S.projAlg_ne_top o (eq_top_iff.mpr fun y _ => by
    obtain ⟨x, rfl⟩ := (corner M (c (S.child o))).surjective y
    exact (mem_arrowAlg M D hlin htrans S).mp (h ▸ Algebra.mem_top))

theorem unit_mem_arrowAlg (o : S.O) (k : (C (c (S.child o)))ˣ)
    (hk : k.val ∈ D.K (S.child o)) : k.val ∈ arrowAlg M D hlin htrans S o :=
  S.unit_mem_projAlg o (cu M (c (S.child o)) k) ((mem_leafK M D).mpr hk)

theorem center_le_arrowAlg (o : S.O) :
    Subalgebra.center F (C (c (S.child o))) ≤ arrowAlg M D hlin htrans S o := fun x hx => by
  obtain ⟨k, hk⟩ := corner_central M (c (S.child o)) (Subalgebra.mem_center_iff.mp hx)
  rw [mem_arrowAlg, hk]
  exact S.scalar_mem_projAlg o k

theorem arrowAlg_normal (o o' : S.O) (g : G) (e : S.pres.ρ.act o g = o')
    (p : ρ.act (c (S.child o)) g = c (S.child o')) (x : C (c (S.child o'))) :
    x ∈ arrowAlg M D hlin htrans S o' ↔
      (D.U (S.child o) g).val * M.pull p x * ((D.U (S.child o) g)⁻¹).val ∈
        arrowAlg M D hlin htrans S o := by
  subst e
  have h : corner M (c (S.child o))
      ((D.U (S.child o) g).val * M.pull p x * ((D.U (S.child o) g)⁻¹).val) =
      (cu M (c (S.child o)) (D.U (S.child o) g)).val *
        (centerData M).motion.pull p (corner M _ x) *
          ((cu M (c (S.child o)) (D.U (S.child o) g))⁻¹).val := by
    rw [map_mul, map_mul, corner_pull]
    rfl
  rw [mem_arrowAlg, mem_arrowAlg, h]
  exact S.projAlg_normal o g (corner M _ x)

variable {n : ℕ} (e : S.O ≃ Fin n)

/-- The action on the enumerated arrow indices. -/
def arrowAction : RightAction G (Fin n) where
  act i g := e (S.pres.ρ.act (e.symm i) g)
  act_one i := by rw [S.pres.ρ.act_one, e.apply_symm_apply]
  act_mul i g h := by rw [e.symm_apply_apply, S.pres.ρ.act_mul]

theorem arrowAction_trans (i j : Fin n) :
    ∃ g, (arrowAction M D hlin htrans S e).act i g = j := by
  obtain ⟨g, hg⟩ := S.trans (e.symm i) (e.symm j)
  exact ⟨g, by
    change e (S.pres.ρ.act (e.symm i) g) = j
    rw [hg, e.apply_symm_apply]⟩

/-- The enlargement of the leaf family on the enumerated arrow indices. -/
def arrowEnlargement :
    Enlargement D (arrowAction M D hlin htrans S e) (fun i => S.child (e.symm i)) where
  equiv i g := by
    change S.child (e.symm (e (S.pres.ρ.act (e.symm i) g))) = _
    rw [e.symm_apply_apply, S.child_equiv]
  K i := arrowAlg M D hlin htrans S (e.symm i)
  proper i := arrowAlg_ne_top M D hlin htrans S (e.symm i)
  unit i := unit_mem_arrowAlg M D hlin htrans S (e.symm i)
  normal i g x :=
    arrowAlg_normal M D hlin htrans S (e.symm i) _ g
      (e.symm_apply_apply (S.pres.ρ.act (e.symm i) g)).symm _ x

end ArrowModel

section ArrowDemand

variable {F G W : Type} [Field F] [Finite F] [Group G] [Ring W] [Algebra F W] [Finite W]
    {P R : Family F G W} {x y : W} {d : Hand}
    [∀ i : (vertex P R d).Center, IsSimpleRing (Corner i)]
    (A : Demand P R x y d)
    (hlin : ∀ z, Subalgebra.center F (Corner (A.c z)) ≤ A.rules.K z)

/-- The arrow system of a linear demand. -/
def demandArrows : ArrowSystem (endpointData P R d) (demandLeaves A hlin) :=
  haveI : Nonempty A.Index := ⟨A.first⟩
  convert (demandLeaves A hlin)

/-- The number of arrow indices. -/
def arrowCount : ℕ := Fintype.card (demandArrows A hlin).O

/-- The enumeration of the arrow indices. -/
def arrowEnum : (demandArrows A hlin).O ≃ Fin (arrowCount A hlin) :=
  Fintype.equivFin _

/-- The leaf below an enumerated arrow index. -/
def arrowLeaf (i : Fin (arrowCount A hlin)) : A.Index :=
  (demandArrows A hlin).child ((arrowEnum A hlin).symm i)

theorem arrowLeaf_surjective : Function.Surjective (arrowLeaf A hlin) := fun z => by
  obtain ⟨o, ho⟩ := (demandArrows A hlin).child_surj z
  exact ⟨arrowEnum A hlin o, by rw [arrowLeaf, Equiv.symm_apply_apply, ho]⟩

theorem arrowCount_pos : 0 < arrowCount A hlin := by
  obtain ⟨i, -⟩ := arrowLeaf_surjective A hlin A.first
  exact i.pos

/-- The relaxed demand on the arrow indices of a linear demand. -/
def arrowDemand : Demand P R x y d :=
  relaxDemand A (arrowCount_pos A hlin)
    (arrowAction (vertex P R d).motion A.rules hlin A.trans (demandArrows A hlin)
      (arrowEnum A hlin))
    (arrowAction_trans (vertex P R d).motion A.rules hlin A.trans (demandArrows A hlin)
      (arrowEnum A hlin))
    (arrowLeaf A hlin)
    (arrowEnlargement (vertex P R d).motion A.rules hlin A.trans (demandArrows A hlin)
      (arrowEnum A hlin))

theorem arrowDemand_c (i : (arrowDemand A hlin).Index) :
    (arrowDemand A hlin).c i = A.c (arrowLeaf A hlin i) := rfl

theorem arrowLeaf_act (i : (arrowDemand A hlin).Index) (g : G) :
    arrowLeaf A hlin ((arrowDemand A hlin).action.act i g) =
      A.action.act (arrowLeaf A hlin i) g :=
  (arrowEnlargement (vertex P R d).motion A.rules hlin A.trans (demandArrows A hlin)
    (arrowEnum A hlin)).equiv i g

theorem arrowDemand_size : (arrowDemand A hlin).size = A.size :=
  relaxDemand_size A _ _ _ _ _

/-- The relaxed demand is linear. -/
theorem arrowDemand_linear (i : (arrowDemand A hlin).Index) :
    Subalgebra.center F (Corner ((arrowDemand A hlin).c i)) ≤ (arrowDemand A hlin).rules.K i :=
  center_le_arrowAlg (vertex P R d).motion A.rules hlin A.trans (demandArrows A hlin) _

/-- The kernels of the relaxed demand contain the units of the kernels below. -/
theorem arrowDemand_unit (i : (arrowDemand A hlin).Index)
    (k : (Corner (A.c (arrowLeaf A hlin i)))ˣ) (hk : k.val ∈ A.rules.K (arrowLeaf A hlin i)) :
    k.val ∈ (arrowDemand A hlin).rules.K i :=
  unit_mem_arrowAlg (vertex P R d).motion A.rules hlin A.trans (demandArrows A hlin) _ k hk

/-- The source cosets of the relaxed demand contain those of the leaf below. -/
theorem arrowDemand_S (i : (arrowDemand A hlin).Index) (g : G)
    (u : (Corner (A.c (arrowLeaf A hlin i)))ˣ) (hu : u ∈ A.rules.S (arrowLeaf A hlin i) g) :
    u ∈ (arrowDemand A hlin).rules.S i g :=
  Enlargement.leaves_S _ hu

/-- The target cosets of the relaxed demand contain those of the leaf below. -/
theorem arrowDemand_T (i : (arrowDemand A hlin).Index) (g : G)
    (u : (Corner (A.c (arrowLeaf A hlin i)))ˣ) (hu : u ∈ A.rules.T (arrowLeaf A hlin i) g) :
    u ∈ (arrowDemand A hlin).rules.T i g :=
  Enlargement.leaves_T _ hu

end ArrowDemand

end GI.Auxiliary.SingleExponential.Components.Synchronization
