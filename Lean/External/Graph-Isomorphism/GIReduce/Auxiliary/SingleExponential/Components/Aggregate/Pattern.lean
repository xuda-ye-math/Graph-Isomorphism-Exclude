module

public import GIReduce.Auxiliary.SingleExponential.Components.Aggregate.Cluster

@[expose] public section

/-!
# Every genuine comparison moves the aggregate ideals

Congruence on one rectangle transports its annihilator. Equivariance
of each cover fiber extends this to the whole aggregate, and the
dimension color comparison can therefore discard no valid label.
-/

noncomputable section
set_option autoImplicit false

namespace GI.Auxiliary.SingleExponential.Components.Aggregate

open GI.Auxiliary.Residue Ideals Covering Module

variable {F G W : Type} [Field F] [Group G] [Ring W] [Algebra F W]
    [Finite W] [DecidableEq W] {P R : Family F G W} {V : Submodule F W}
    {x y : W} {d : Hand} {o : Orbit P R} {a : o.Index} {D : Deck G}

def ideal (d : Hand) (o : Orbit P R) (a : o.Index) (D : Deck G) (x : W) (i : D.Index) :=
  space P R d (center d o a D i) (batch o a D i) x

theorem mem_ideal (d : Hand) (o : Orbit P R) (a : o.Index) (D : Deck G) (x : W)
    (h : Invariant P R V) (hx : x ∈ V) (i : D.Index) (b : Corner (center d o a D i)) :
    b ∈ ideal d o a D x i ↔
    ∀ t ∈ D.subset o.action a i, act d (o.value x t) b.val.val = 0 := by
  rw [ideal,mem d _ _ h hx (batch_injective o a D i)]
  constructor
  · intro e t ht
    obtain ⟨j,rfl⟩ := List.get_of_mem ((D.mem_rows _ _ _ _).mpr ht)
    exact e j
  · exact fun e j => e _ ((D.mem_rows _ _ _ _).mp (List.get_mem _ j))

namespace Cluster

variable (u : Cluster V x y d o a D)

variable [Module.Finite F W]

def pattern : Pattern F (vertex P R d).labels Corner D.action (center d o a D) d where
  equivariance := u.moves
  X := ideal d o a D x
  Y := ideal d o a D y
  first _ := stable_space _ _ _ _ _ _
  second _ := stable_space _ _ _ _ _ _
  pos i := positive d _ _ u.invariant u.source (u.bound i)
  proper i := by
    let := each o a D i
    exact proper d _ _ u.invariant u.source (batch_injective o a D i) (u.assigns i)
      (fun _ => u.live _)

variable {g : G} {p r : Wˣ}

omit [Module.Finite F W] in
theorem carry_ideal {w : W} (hw : w ∈ V) (e : Pass P R x w g p r) (i : D.Index) :
    Maps (ideal d o a D x i) (ideal d o a D w (D.action.act i g))
      (carry ((vertex P R d).motion.pull (u.moves i g).symm)
        ((vertex P R d).correction _ (allowed d e))) := by
  intro b
  rw [mem_ideal d o a D _ u.invariant hw,mem_ideal d o a D _ u.invariant u.source]
  have step (t : o.Index) : act d (o.value w (o.action.act t g)) b.val.val = 0 ↔
      act d (o.value x t) (carry ((vertex P R d).motion.pull (u.moves i g).symm)
        ((vertex P R d).correction _ (allowed d e)) b).val.val = 0 := by
    rw [Orbit.value,← o.carries]
    exact transports d (u.moves i g).symm (cut_pass e (o.addr t)) b
  constructor
  · exact fun k t ht => (step t).mp (k _ ((D.subset_move _ _ _ _ _).mpr ht))
  · intro k t ht
    obtain ⟨s,rfl⟩ := (o.action.actEquiv g).surjective t
    exact (step s).mpr (k _ ((D.subset_move _ _ _ _ _).mp ht))

theorem colors : solutions P R x y ⊆ u.pattern.colors := by
  rintro g ⟨p,r,e⟩ i
  exact Maps.rank _ _ _ (u.carry_ideal u.target e i)

end Cluster

end GI.Auxiliary.SingleExponential.Components.Aggregate
