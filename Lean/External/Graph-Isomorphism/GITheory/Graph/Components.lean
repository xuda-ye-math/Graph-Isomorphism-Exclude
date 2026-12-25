module

public import Mathlib.SetTheory.Cardinal.NatCard
public import GITheory.Graph.RootPair

@[expose] public section

/-!
# Disconnected inputs and component multiplicities

An isomorphism induces a bijection of components. Conversely, the stored
component isomorphisms assemble to a vertex bijection when their components
are paired by a bijection. Both statements include empty graphs.
-/

namespace GI.Graph

open SimpleGraph

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

theorem component_count [Finite V] (G : SimpleGraph V) :
    Nat.card G.ConnectedComponent ≤ Nat.card V :=
  Nat.card_le_card_of_surjective G.connectedComponentMk Quot.mk_surjective

theorem component_size [Finite V] (c : G.ConnectedComponent) : Nat.card c ≤ Nat.card V :=
  Nat.card_le_card_of_injective (fun x : c => x.val) Subtype.val_injective

theorem degreeBound_component [Finite V] {d : ℕ} (hG : DegreeBound G d)
    (c : G.ConnectedComponent) : DegreeBound c.toSimpleGraph d := by
  intro x
  refine le_trans ?_ (hG x.val)
  rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
  exact Nat.card_le_card_of_injective
    (fun y : c.toSimpleGraph.neighborSet x => (⟨y.val.val, y.property⟩ : G.neighborSet x.val))
    (fun _ _ h => Subtype.ext (Subtype.ext (congrArg (fun z : G.neighborSet x.val => z.val) h)))

def componentIso (f : G ≃g H) (c : G.ConnectedComponent) :
    c.toSimpleGraph ≃g (f.connectedComponentEquiv c).toSimpleGraph where
  toEquiv := ConnectedComponent.isoEquivSupp f c
  map_rel_iff' := f.map_adj_iff

variable (π : G.ConnectedComponent ≃ H.ConnectedComponent)
  (f : ∀ c : G.ConnectedComponent, c.toSimpleGraph ≃g (π c).toSimpleGraph)

/-- Separate a vertex into its component and its position in that component,
apply the stored maps and remove the component tag. -/
def assembleEquiv : V ≃ W :=
  (Equiv.sigmaFiberEquiv G.connectedComponentMk).symm.trans
    ((Equiv.sigmaCongr π (fun c => (f c).toEquiv)).trans
      (Equiv.sigmaFiberEquiv H.connectedComponentMk))

theorem assemble_apply (c : G.ConnectedComponent) (x : c) :
    assembleEquiv π f x.val = (f c x).val := by
  rcases x with ⟨x, hx⟩
  change G.connectedComponentMk x = c at hx
  subst c
  rfl

theorem assemble_component (x : V) :
    H.connectedComponentMk (assembleEquiv π f x) = π (G.connectedComponentMk x) :=
  (f _ ⟨x, rfl⟩).property

theorem assemble_adj {x y : V} :
    H.Adj (assembleEquiv π f x) (assembleEquiv π f y) ↔ G.Adj x y := by
  by_cases e : G.connectedComponentMk x = G.connectedComponentMk y
  · let c := G.connectedComponentMk x
    let u : c := ⟨x, rfl⟩
    let v : c := ⟨y, e.symm⟩
    change H.Adj (assembleEquiv π f u.val) (assembleEquiv π f v.val) ↔ _
    rw [assemble_apply π f c u, assemble_apply π f c v]
    exact (f c).map_adj_iff
  · refine iff_of_false (fun h => e ?_) (fun h => e (ConnectedComponent.connectedComponentMk_eq_of_adj h))
    have E := ConnectedComponent.connectedComponentMk_eq_of_adj h
    rw [assemble_component, assemble_component] at E
    exact π.injective E

def assemble : G ≃g H where
  toEquiv := assembleEquiv π f
  map_rel_iff' := assemble_adj π f

theorem iso_iff_components :
    Nonempty (G ≃g H) ↔
      ∃ π : G.ConnectedComponent ≃ H.ConnectedComponent,
        ∀ c, Nonempty (c.toSimpleGraph ≃g (π c).toSimpleGraph) := by
  constructor
  · rintro ⟨e⟩
    exact ⟨e.connectedComponentEquiv, fun c => ⟨componentIso e c⟩⟩
  · rintro ⟨p, h⟩
    exact ⟨assemble p (fun c => (h c).some)⟩

section Multiplicity

variable {I J Z : Type*} {left : I → Z} {right : J → Z}

/-- Every class label appears equally often in both inputs. -/
def Balanced (left : I → Z) (right : J → Z) : Prop :=
  ∀ z : Z, Nat.card {i // left i = z} = Nat.card {j // right j = z}

theorem balanced_of_pairing (p : I ≃ J) (h : ∀ i, left i = right (p i)) :
    Balanced left right :=
  fun _ => Nat.card_congr (Equiv.subtypeEquiv p (fun i => by rw [h i]))

variable [Finite I] [Finite J]

/-- Pair equal-ranked entries in each label fiber. -/
noncomputable def pairing (h : Balanced left right) : I ≃ J :=
  Equiv.ofFiberEquiv fun z =>
    (Finite.equivFin {i // left i = z}).trans
      ((finCongr (h z)).trans (Finite.equivFin {j // right j = z}).symm)

theorem pairing_label (h : Balanced left right) (i : I) : left i = right (pairing h i) :=
  (Equiv.ofFiberEquiv_map _ i).symm

theorem balanced_iff_pairing :
    Balanced left right ↔ ∃ p : I ≃ J, ∀ i, left i = right (p i) :=
  ⟨fun h => ⟨pairing h, pairing_label h⟩, fun ⟨p, h⟩ => balanced_of_pairing p h⟩

end Multiplicity

/-- Any complete system of common component labels detects precisely the
isomorphic graphs by equality of multiplicities. -/
theorem balanced_components_iff [Finite V] [Finite W] {Z : Type*}
    (left : G.ConnectedComponent → Z) (right : H.ConnectedComponent → Z)
    (labels : ∀ c t, left c = right t ↔ Nonempty (c.toSimpleGraph ≃g t.toSimpleGraph)) :
    Balanced left right ↔ Nonempty (G ≃g H) := by
  rw [balanced_iff_pairing, iso_iff_components]
  exact exists_congr fun _ => forall_congr' fun _ => labels _ _

end GI.Graph
