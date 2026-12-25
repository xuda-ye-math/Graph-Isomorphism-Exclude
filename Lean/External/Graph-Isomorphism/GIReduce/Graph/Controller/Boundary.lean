module

public import GIReduce.Graph.Controller.Widths

@[expose] public section

/-!
# Counting flags by crossing edges

An explored set contributes its vertices and each edge directed from
a vertex of the set to one outside. The latter edge necessarily ends
in the very next layer.
-/

noncomputable section

namespace GI.Graph

open SimpleGraph

variable {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}

def crossing (G : SimpleGraph V) (S : Set V) : Set (V × V) :=
  {e | e.1 ∈ S ∧ G.Adj e.1 e.2 ∧ e.2 ∉ S}

def boundarySize (G : SimpleGraph V) (S : Set V) := S.ncard + (crossing G S).ncard

def crossingEquiv (G : SimpleGraph V) (R : Set V) (k : ℕ) :
    Flag G R k ≃ crossing G (explored G R k) where
  toFun f := ⟨((origin f).val, (endpoint f).val),
    (origin f).property, flag_adj f, (endpoint f).property.2⟩
  invFun e :=
    ⟨(⟨e.val.1,e.property.1⟩,⟨e.val.2,outside_neighbor ⟨e.val.1,e.property.1⟩
      e.val.2 e.property.2.1 e.property.2.2⟩),e.property.2.1⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem degree_boundary [Finite V] (G : SimpleGraph V) (R : Set V) (k : ℕ) :
    flagDegree G R k = boundarySize G (explored G R k) := by
  rw [flagDegree_eq, Nat.card_congr (crossingEquiv G R k), Nat.card_coe_set_eq]
  rfl

theorem explored_union (G : SimpleGraph V) (S T : Set V) (k : ℕ) :
    explored G (S ∪ T) k = explored G S k ∪ explored G T k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    ext y
    simp only [mem_explored_succ, ih, Set.mem_union]
    constructor
    · rintro ((hy | hy) | ⟨x, hx | hx, hxy⟩)
      · exact .inl (.inl hy)
      · exact .inr (.inl hy)
      · exact .inl (.inr ⟨x,hx,hxy⟩)
      · exact .inr (.inr ⟨x,hx,hxy⟩)
    · rintro ((hy | ⟨x,hx,hxy⟩) | (hy | ⟨x,hx,hxy⟩))
      · exact .inl (.inl hy)
      · exact .inr ⟨x,.inl hx,hxy⟩
      · exact .inl (.inr hy)
      · exact .inr ⟨x,.inr hx,hxy⟩

theorem boundary_union [Finite V] {S T : Set V}
    (hd : Disjoint S T) (ha : ∀ x ∈ S, ∀ y ∈ T, ¬ G.Adj x y) :
    boundarySize G (S ∪ T) = boundarySize G S + boundarySize G T := by
  have eq : crossing G (S ∪ T) = crossing G S ∪ crossing G T := by
    ext ⟨x,y⟩
    change (x ∈ S ∪ T ∧ G.Adj x y ∧ y ∉ S ∪ T) ↔
      (x ∈ S ∧ G.Adj x y ∧ y ∉ S) ∨ (x ∈ T ∧ G.Adj x y ∧ y ∉ T)
    constructor
    · rintro ⟨hx|hx,hxy,hy⟩
      · exact .inl ⟨hx,hxy,fun h => hy (.inl h)⟩
      · exact .inr ⟨hx,hxy,fun h => hy (.inr h)⟩
    · rintro (⟨hx,hxy,hy⟩ | ⟨hx,hxy,hy⟩)
      · exact ⟨.inl hx,hxy,fun h => h.elim hy (fun e => ha x hx y e hxy)⟩
      · exact ⟨.inr hx,hxy,fun h => h.elim (fun e => ha y e x hx hxy.symm) hy⟩
  have separate : Disjoint (crossing G S) (crossing G T) :=
    Set.disjoint_left.mpr fun _ h₁ h₂ => Set.disjoint_left.mp hd h₁.1 h₂.1
  unfold boundarySize
  rw [eq,Set.ncard_union_eq hd,Set.ncard_union_eq separate]
  omega

/-- A vertex embedding whose image is a union of components. -/
structure ClosedRange (G : SimpleGraph V) (H : SimpleGraph W) (f : V → W) : Prop where
  inj : Function.Injective f
  adj : ∀ x y, H.Adj (f x) (f y) ↔ G.Adj x y
  closed : ∀ x y, H.Adj (f x) y → ∃ z, f z = y

namespace ClosedRange

variable {f : V → W} (h : ClosedRange G H f)

include h

theorem reached (S : Set V) (k : ℕ) :
    explored H (f '' S) k = f '' explored G S k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    ext y
    rw [mem_explored_succ, ih]
    constructor
    · rintro (⟨x,hx,rfl⟩ | ⟨_,⟨x,hx,rfl⟩,e⟩)
      · exact ⟨x,.inl hx,rfl⟩
      · obtain ⟨z,rfl⟩ := h.closed _ _ e
        exact ⟨z,.inr ⟨x,hx,(h.adj _ _).mp e⟩,rfl⟩
    · rintro ⟨x,hx,rfl⟩
      rcases (mem_explored_succ ..).mp hx with hx | ⟨a,ha,e⟩
      · exact .inl ⟨x,hx,rfl⟩
      · exact .inr ⟨f a,⟨a,ha,rfl⟩,(h.adj _ _).mpr e⟩

theorem edges (S : Set V) : crossing H (f '' S) = Prod.map f f '' crossing G S := by
  ext ⟨x,y⟩
  constructor
  · rintro ⟨⟨a,ha,eq⟩,e,hy⟩
    change f a = x at eq
    subst x
    obtain ⟨b,rfl⟩ := h.closed _ y e
    exact ⟨(a,b),⟨ha,(h.adj a b).mp e,fun hb => hy ⟨b,hb,rfl⟩⟩,rfl⟩
  · rintro ⟨⟨a,b⟩,⟨ha,e,hb⟩,eq⟩
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    exact ⟨⟨a,ha,rfl⟩,(h.adj a b).mpr e,by
      rintro ⟨z,hz,he⟩
      exact hb (h.inj he ▸ hz)⟩

theorem boundary (S : Set V) : boundarySize H (f '' S) = boundarySize G S := by
  unfold boundarySize
  rw [h.edges S, Set.ncard_image_of_injective _ h.inj,
    Set.ncard_image_of_injective _ (fun _ _ e => Prod.ext
      (h.inj (congrArg Prod.fst e)) (h.inj (congrArg Prod.snd e)))]

theorem degree [Finite V] [Finite W] (a : V) (k : ℕ) :
    flagDegree H {f a} k = flagDegree G {a} k := by
  rw [degree_boundary, degree_boundary, ← Set.image_singleton, h.reached, h.boundary]

end ClosedRange

end GI.Graph
