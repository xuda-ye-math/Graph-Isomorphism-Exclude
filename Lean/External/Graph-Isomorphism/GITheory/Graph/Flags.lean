module

public import GIModel.Action
public import GITheory.Graph.Layers
public import Mathlib.SetTheory.Cardinal.Finite

@[expose] public section

/-!
# Incidence flags and the degree colors

The two coordinates of a flag have different types. This prevents confusing
the old vertex that owns it with the new vertex represented by its class.
-/

namespace GI.Graph

open SimpleGraph

variable {V : Type*} (G : SimpleGraph V) (R : Set V) (k : ℕ)

/-- The color retained even before all neighbors have been exposed. -/
noncomputable def color (x : V) : ℕ := (G.neighborSet x).ncard

/-- The full required invariant for the vertex permutation at a stage. -/
structure Preserves (σ : Equiv.Perm (explored G R k)) : Prop where
  roots : ∀ x, (σ x).val ∈ R ↔ x.val ∈ R
  degree : ∀ x, color G (σ x).val = color G x.val
  adj : ∀ x y, G.Adj (σ x).val (σ y).val ↔ G.Adj x.val y.val

def stageGroup : Subgroup (Equiv.Perm (explored G R k)) where
  carrier := {σ | Preserves G R k σ}
  one_mem' := ⟨fun _ => Iff.rfl, fun _ => rfl, fun _ _ => Iff.rfl⟩
  mul_mem' {σ τ} hσ hτ :=
    ⟨fun x => (hσ.roots (τ x)).trans (hτ.roots x),
     fun x => (hσ.degree (τ x)).trans (hτ.degree x),
     fun x y => (hσ.adj (τ x) (τ y)).trans (hτ.adj x y)⟩
  inv_mem' {σ} hσ := by
    refine ⟨fun x => ?_, fun x => ?_, fun x y => ?_⟩
    · simpa using (hσ.roots (σ⁻¹ x)).symm
    · simpa using (hσ.degree (σ⁻¹ x)).symm
    · simpa using (hσ.adj (σ⁻¹ x) (σ⁻¹ y)).symm

@[simp] theorem mem_stageGroup (σ : Equiv.Perm (explored G R k)) :
    σ ∈ stageGroup G R k ↔ Preserves G R k σ := Iff.rfl

variable {G R k}

def Preserves.toIso {σ : Equiv.Perm (explored G R k)} (h : Preserves G R k σ) :
    G.induce (explored G R k) ≃g G.induce (explored G R k) where
  toEquiv := σ
  map_rel_iff' := h.adj _ _

theorem Preserves.earlier {σ : Equiv.Perm (explored G R k)} (h : Preserves G R k σ)
    {j : ℕ} (hj : j ≤ k) (x : explored G R k) :
    (σ x).val ∈ explored G R j ↔ x.val ∈ explored G R j :=
  iso_preserves_earlier G R hj h.toIso h.roots x

variable (G R k)

/-- One crossing edge, directed from an old vertex to a new one. -/
abbrev Flag := {p : (explored G R k) × (frontier G R k) // G.Adj p.1.val p.2.val}

variable {G R k}

def origin (f : Flag G R k) : explored G R k := f.val.1

def endpoint (f : Flag G R k) : frontier G R k := f.val.2

theorem flag_adj (f : Flag G R k) : G.Adj (origin f).val (endpoint f).val := f.property

theorem flag_ext {f g : Flag G R k} (h : origin f = origin g) (h' : endpoint f = endpoint g) :
    f = g := Subtype.ext (Prod.ext h h')

abbrev FlagsAt (a : explored G R k) := {f : Flag G R k // origin f = a}

theorem endpoint_surjective : Function.Surjective (endpoint (G := G) (R := R) (k := k)) := by
  intro y
  obtain ⟨_, a, ha, hay⟩ := (mem_frontier_iff G R y k).mp y.property
  exact ⟨⟨(⟨a, ha⟩, y), hay⟩, rfl⟩

theorem outside_neighbor (a : explored G R k) (y : V) (h : G.Adj a.val y)
    (hy : y ∉ explored G R k) : y ∈ frontier G R k :=
  (mem_frontier_iff G R _ _).mpr ⟨hy, a.val, a.property, h⟩

/-- The old neighbors and incident flags count all original neighbors once. -/
def neighborFromPart (a : explored G R k) :
    (G.induce (explored G R k)).neighborSet a ⊕ FlagsAt a → G.neighborSet a.val
  | .inl b => ⟨b.val.val, b.property⟩
  | .inr f => ⟨(endpoint f.val).val, by
      have h := flag_adj f.val
      rw [f.property] at h
      exact h⟩

theorem neighborFromPart_bijective (a : explored G R k) :
    Function.Bijective (neighborFromPart a) := by
  constructor
  · rintro (b | f) (c | g) h
    · have he : b.val.val = c.val.val := congrArg (fun z : G.neighborSet a.val => z.val) h
      exact congrArg Sum.inl (Subtype.ext (Subtype.ext he))
    · have he : b.val.val = (endpoint g.val).val := congrArg (fun z : G.neighborSet a.val => z.val) h
      exact ((endpoint g.val).property.2 (he ▸ b.val.property)).elim
    · have he : (endpoint f.val).val = c.val.val := congrArg (fun z : G.neighborSet a.val => z.val) h
      exact ((endpoint f.val).property.2 (he.symm ▸ c.val.property)).elim
    · have he : (endpoint f.val).val = (endpoint g.val).val := congrArg (fun z : G.neighborSet a.val => z.val) h
      exact congrArg Sum.inr (Subtype.ext (flag_ext (f.property.trans g.property.symm)
        (Subtype.ext he)))
  · rintro ⟨y, hy⟩
    by_cases h : y ∈ explored G R k
    · exact ⟨.inl ⟨⟨y, h⟩, hy⟩, rfl⟩
    · exact ⟨.inr ⟨⟨(a, ⟨y, outside_neighbor a y hy h⟩), hy⟩, rfl⟩, rfl⟩

theorem induced_add_flags [Finite V] (a : explored G R k) :
    color (G.induce (explored G R k)) a + Nat.card (FlagsAt a) = color G a.val := by
  have h := Nat.card_congr (Equiv.ofBijective _ (neighborFromPart_bijective a))
  rw [Nat.card_sum, Nat.card_coe_set_eq, Nat.card_coe_set_eq] at h
  exact h

theorem flagsAt_card [Finite V] (a : explored G R k) :
    Nat.card (FlagsAt a) = color G a.val - color (G.induce (explored G R k)) a := by
  rw [← induced_add_flags a, Nat.add_sub_cancel_left]

theorem flagsAt_le [Finite V] {d : ℕ} (h : DegreeBound G d) (a : explored G R k) :
    Nat.card (FlagsAt a) ≤ d :=
  (flagsAt_card a).le.trans ((Nat.sub_le _ _).trans (h a.val))

theorem iso_color {W : Type*} {H : SimpleGraph W} (f : G ≃g H) (x : V) :
    color H (f x) = color G x := by
  simp only [color, ← Nat.card_coe_set_eq]
  exact Nat.card_congr (f.mapNeighborSet x).symm

theorem Preserves.flagsAt_card [Finite V] {σ : Equiv.Perm (explored G R k)}
    (h : Preserves G R k σ) (a : explored G R k) :
    Nat.card (FlagsAt (σ a)) = Nat.card (FlagsAt a) := by
  have he : color (G.induce (explored G R k)) (σ a) =
      color (G.induce (explored G R k)) a := iso_color h.toIso a
  rw [GI.Graph.flagsAt_card, GI.Graph.flagsAt_card, h.degree, he]

theorem flag_card_le [Finite V] :
    Nat.card (Flag G R k) ≤ Nat.card V * Nat.card V := by
  refine (Nat.card_le_card_of_injective (fun f : Flag G R k => f.val)
    Subtype.val_injective).trans ?_
  rw [Nat.card_prod, Nat.card_coe_set_eq, Nat.card_coe_set_eq]
  exact Nat.mul_le_mul (Set.ncard_le_card _) (Set.ncard_le_card _)

end GI.Graph
