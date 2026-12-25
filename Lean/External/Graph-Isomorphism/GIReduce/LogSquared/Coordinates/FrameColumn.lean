module

public import GIReduce.LogSquared.Coordinates.FrameSource
public import GIReduce.Bound.Ordinary.TopPrincipal.Formal.Orbit

@[expose] public section

/-! # A local operator in the common basis of a moving color -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Coordinates.FrameScale

open GI.Vector.Coordinates GI.Position.Batches.Mixed Module

variable {F G S τ β : Type} [Field F] [Group G] [Fintype S] [DecidableEq S] [DecidableEq τ]
    [Fintype β] [DecidableEq β] {B : β → Type} [∀ b, Fintype (B b)]
    [∀ b, DecidableEq (B b)] (L : GI.Vector.Coordinates.Table G S τ B)
    {V : τ → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module F (V i)]
    (R : ∀ i, Normalized F (L.groups i) (V i))
    (C : ∀ i, Σ m : ℕ, Basis (Fin m) F (V i))

private def cross {i j : τ ⊕ β} (e : i = j) (u : G) (h : u ∈ L.layout.locals i) :
    GI.Vector.Coordinates.Table.Space F V i ≃ₗ[F] GI.Vector.Coordinates.Table.Space F V j := by
  subst j
  exact (L.actions R i).act ⟨u,h⟩

omit [DecidableEq S] [∀ b, DecidableEq (B b)] in
private theorem cross_column {i j : τ} (e : i = j) (a : L.groups j)
    {u : G} (hu : u ∈ L.groups i) (ha : u = a.val)
    (s : Fin (C i).1) :
    ∃ t : Fin (C j).1, t.val = s.val ∧
      cross L R (congrArg Sum.inl e) u hu ((C i).2 s) = (R j).act a ((C j).2 t) := by
  subst j u
  exact ⟨s,rfl,rfl⟩

private theorem cross_row (g : L.layout.ambient) (x y : L.layout.LocalRow)
    (h : L.layout.smallPermutation g x = y)
    (e : L.layout.color y.val = L.layout.color x.val)
    (v : L.layout.Small (GI.Vector.Coordinates.Table.Space F V) y) :
    ((L.layout.smallMotion (L.actions R)).identify g x y h).symm v =
      cross L R e (g.val.base y.val) (L.layout.local_mem g _) v := by
  subst y
  rfl

theorem row_column (g : L.layout.ambient) (x y : S)
    (h : L.layout.smallPermutation g (L.slotEquiv.symm x) = L.slotEquiv.symm y)
    (a : L.groups (L.kind x)) (ha : g.val.base (g.val.outer (.inl x)) = a.val)
    (s : Fin (C (L.kind y)).1) :
    ∃ t : Fin (C (L.kind x)).1, t.val = s.val ∧
      ((L.layout.smallMotion (L.actions R)).identify g _ _ h).symm ((C (L.kind y)).2 s) =
        (R (L.kind x)).act a ((C (L.kind x)).2 t) := by
  have e : L.layout.color (g.val.outer (.inl x)) = Sum.inl (L.kind x) :=
    L.layout.color_eq g (.inl x)
  have f : g.val.outer (.inl x) = Sum.inl y := congrArg Subtype.val h
  rw [f] at e
  have he : L.kind y = L.kind x := Sum.inl.inj e
  have hb : g.val.base (.inl y) ∈ L.groups (L.kind y) := L.layout.local_mem g (.inl y)
  rw [f] at ha
  obtain ⟨t,ht,k⟩ := cross_column L R C he a hb ha s
  refine ⟨t,ht,?_⟩
  exact (cross_row L R g _ _ h (congrArg Sum.inl he) _).trans k

end GI.LogSquared.Coordinates.FrameScale
end
