module

public import GIReduce.Bound.Ordinary.TopPrincipal.Decompose.System
public import GIReduce.Bound.Ordinary.TopPrincipal.Decompose.Nested

@[expose] public section

/-!
# Full families from ascending chains of split matrix algebras

Successive relative centralizers commute because each earlier one
already lies in the lower algebra of the later step. Their join is
the top algebra by induction along the chain.
-/

noncomputable section

namespace GI.Vector.Coordinates.Decompose

open Module GI.FiniteAlgebra
open scoped TensorProduct

variable {F G U : Type} [Field F] [Group G] [AddCommGroup U] [Module F U]

theorem centralizer_normalized (A : Subalgebra F (End F U))
    (e : End F U ≃ₐ[F] End F U) (h : A.map e.toAlgHom = A) :
    (Subalgebra.centralizer F (A : Set (End F U))).map e.toAlgHom =
      Subalgebra.centralizer F (A : Set (End F U)) := by
  apply le_antisymm
  · rintro _ ⟨x,hx,rfl⟩
    apply (Subalgebra.mem_centralizer_iff F).mpr
    intro y hy
    obtain ⟨z,hz,rfl⟩ := h.ge hy
    change e z * e x = e x * e z
    rw [← map_mul,← map_mul]
    exact congrArg e ((Subalgebra.mem_centralizer_iff F).mp hx _ hz)
  · intro y hy
    refine ⟨e.symm y,?_,e.apply_symm_apply _⟩
    apply (Subalgebra.mem_centralizer_iff F).mpr
    intro x hx
    apply e.injective
    rw [map_mul,map_mul,e.apply_symm_apply]
    exact (Subalgebra.mem_centralizer_iff F).mp hy (e x) (h.le ⟨x,hx,rfl⟩)

variable {n : ℕ} (A : Fin (n+1) → Subalgebra F (End F U))
    {V : Fin n → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module F (V i)]
    (f : ∀ i, End F (V i) →ₐ[F] End F U)
    (hr : ∀ i : Fin n, (f i).range =
      A i.succ ⊓ Subalgebra.centralizer F (A i.castSucc : Set (End F U)))

include hr in
theorem chain_commute (hm : Monotone A) (i j : Fin n) (hij : i ≠ j)
    (a : End F (V i)) (b : End F (V j)) : Commute (f i a) (f j b) := by
  have aux (k l : Fin n) (h : k < l) (x : End F (V k)) (y : End F (V l)) :
      Commute (f k x) (f l y) := by
    have hx := ((hr k).le (show f k x ∈ (f k).range from ⟨x,rfl⟩)).1
    have hy := ((hr l).le (show f l y ∈ (f l).range from ⟨y,rfl⟩)).2
    exact (Subalgebra.mem_centralizer_iff F).mp hy _
      (hm (show k.succ ≤ l.castSucc from h) hx)
  exact (lt_or_gt_of_ne hij).elim (fun h => aux i j h a b) (fun h => (aux j i h b a).symm)

theorem chain_full (h0 : A 0 = ⊥) (ht : A (Fin.last n) = ⊤)
    (hj : ∀ i : Fin n, A i.castSucc ⊔ (f i).range = A i.succ) :
    (⨆ i, (f i).range) = ⊤ := by
  have h (k : Fin (n+1)) : A k ≤ ⨆ i, (f i).range := by
    induction k using Fin.induction with
    | zero => rw [h0]; exact bot_le
    | succ i ih =>
      rw [← hj]
      exact sup_le ih (le_iSup (fun j => (f j).range) i)
  exact top_unique (ht.ge.trans (h _))

def chainSystem (ρ : LinearRight F G U)
    (hi : ∀ i, Function.Injective (f i))
    (hm : Monotone A) (h0 : A 0 = ⊥) (ht : A (Fin.last n) = ⊤)
    (hj : ∀ i : Fin n, A i.castSucc ⊔ (f i).range = A i.succ)
    (hn : ∀ i g, (A i).map (LinearEquiv.conjAlgEquiv F (ρ.equiv g)).toAlgHom = A i) :
    System ρ 1 V where
  f := f
  hi := hi
  hc := chain_commute A f hr hm
  hn g i := by
    let e := LinearEquiv.conjAlgEquiv F (ρ.equiv g)
    change (f i).range.map e.toAlgHom = (f i).range
    rw [hr,Algebra.map_inf _ e.injective,centralizer_normalized _ _ (hn _ _),hn]
  full := chain_full A f h0 ht hj

end GI.Vector.Coordinates.Decompose
