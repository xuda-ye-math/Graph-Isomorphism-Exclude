module

public import GIReduce.Bound.Ordinary.TopPrincipal.Quartic.Independent.Fixed
public import GIReduce.Vector.Homogeneous.Quartic.Terminal.Chief.Moving.Rows
public import GIReduce.Vector.Homogeneous.Quartic.Terminal.Chief.Moving.Order

@[expose] public section

/-!
# Ordered equations for one independent action

Each pair (b,c) represents the equation T b = c T on prime-field
matrices. Scalar equations stay present even when both lists of slots
are empty. Active rows are taken at the source of the indicated output.
-/

noncomputable section

namespace GI.Vector.Affine.Frame.Chief

open Module GI.FiniteAlgebra GI.Vector.Coordinates GI.Vector.Coordinates.Independent

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0,0} p P d} (C : N.Chief) [DecidableEq P]
    (w : Route C.activePerm)

structure independentEquations (T : End (ZMod p) N.V) : Prop where
  scalars : ∀ i, T * (N.scalarOperators i).val = (N.scalarOperators i).val * T
  active : ∀ x b, b ∈ C.activeAlgebra (w.source x) →
    T * b = N.action.onEnd.act (w.letter x) b * T
  other : ∀ j : C.otherSlots, ∀ b ∈ C.slotRows j.val, T * b = b * T

def independentPairs : List (End (ZMod p) N.V × End (ZMod p) N.V) :=
  (List.ofFn fun i => ((N.scalarOperators i).val,(N.scalarOperators i).val)) ++
    (C.lineSlots.flatMap fun j => (C.slotRows j.val).map fun b => (b,b)) ++
    (C.activeRows.flatMap fun x => (C.activeAlgebra (w.source x)).map
      fun b => (b,N.action.onEnd.act (w.letter x) b))

theorem independentEquations_iff (T : End (ZMod p) N.V) :
    C.independentEquations w T ↔ ∀ t ∈ C.independentPairs w, T*t.1 = t.2*T := by
  rw [independentPairs,List.forall_mem_append,List.forall_mem_append]
  constructor
  · intro h
    refine ⟨⟨?_,?_⟩,?_⟩
    · intro t ht
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ht
      exact h.scalars i
    · intro t ht
      obtain ⟨j,_,hj⟩ := List.mem_flatMap.mp ht
      obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hj
      exact h.other j b hb
    intro t ht
    obtain ⟨x,_,hx⟩ := List.mem_flatMap.mp ht
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hx
    exact h.active x b hb
  rintro ⟨⟨hs,ho⟩,ha⟩
  refine ⟨fun i => hs _ (List.mem_ofFn.mpr ⟨i,rfl⟩),?_,?_⟩
  · exact fun x b hb => ha _ (List.mem_flatMap.mpr
      ⟨x,C.activeRows_spec.full x,List.mem_map.mpr ⟨b,hb,rfl⟩⟩)
  exact fun j b hb => ho _ (List.mem_flatMap.mpr
    ⟨j,C.lineSlots_spec.full j,List.mem_map.mpr ⟨b,hb,rfl⟩⟩)

end GI.Vector.Affine.Frame.Chief

