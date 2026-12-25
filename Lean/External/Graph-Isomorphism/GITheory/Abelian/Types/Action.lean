module

public import GITheory.Abelian.Types.Components

@[expose] public section

/-!
# The action on the simple types

The acting group normalizes the commutant of a normal subgroup. Its action
on primitive central idempotents therefore permutes the isotypic components.
The normal subgroup is in the kernel. Each full stabilizer acts simply on
the corresponding component when the original action is simple.
-/

namespace GI.Abelian.Types

open GI.FiniteAlgebra GI.Vector.Affine Module GI.FiniteAlgebra.Solvable

variable {F G V : Type*} [Field F] [Group G] [AddCommGroup V] [Module F V]
    {ρ : LinearRight F G V} {H : Subgroup G} {U W : Submodule F V}

variable (ρ H) [H.Normal]

theorem normalized : ρ.Normalizes (ρ.intertwiners H) := by
  intro g T hT
  apply (ρ.intertwiners_iff _ _).mpr
  intro k hk
  have he := (ρ.intertwiners_iff _ _).mp hT (g*k*g⁻¹)
    (Subgroup.Normal.conj_mem k hk g)
  rw [← ρ.onEnd.act_mul,show g*k = g*k*g⁻¹*g from (inv_mul_cancel_right _ _).symm,
    ρ.onEnd.act_mul,he]

def action : RightAction G (Index ρ H) := ρ.onLabels (normalized ρ H)

variable {ρ H}

theorem move (a : Index ρ H) (g : G) :
    (part a).map (ρ.act g) = part ((action ρ H).act a g) :=
  ρ.move_range (normalized ρ H) _ _

theorem moved (a : Index ρ H) (g : G) {v : V} (hv : v ∈ part a) :
    ρ.act g v ∈ part ((action ρ H).act a g) :=
  ρ.part_move_mem (normalized ρ H) _ _ hv

theorem fixes (a : Index ρ H) {g : G} (hg : g ∈ H) :
    (action ρ H).act a g = a :=
  Subtype.ext (Subtype.ext ((ρ.intertwiners_iff _ _).mp a.val.property _ hg))

variable (ρ H)

theorem in_kernel : H ≤ (action ρ H).toPerm.ker := by
  intro g hg
  exact MonoidHom.mem_ker.mpr (Equiv.Perm.ext fun a => fixes a (H.inv_mem hg))

def topAction : RightAction (G ⧸ H) (Index ρ H) :=
  RightAction.ofPerm (QuotientGroup.lift H (action ρ H).toPerm (in_kernel ρ H))

variable {ρ H}

theorem top_apply (a : Index ρ H) (g : G) :
    (topAction ρ H).act a (QuotientGroup.mk g) = (action ρ H).act a g :=
  (action ρ H).inv_toPerm_apply g a

theorem transitive (H : Subgroup G) [H.Normal] (hs : ρ.Simple) :
    (action ρ H).Transitive :=
  ρ.labels_transitive (normalized ρ H) hs

theorem top_transitive (H : Subgroup G) [H.Normal] (hs : ρ.Simple) :
    (topAction ρ H).Transitive := by
  intro a b
  obtain ⟨g,hg⟩ := transitive H hs a b
  exact ⟨QuotientGroup.mk g,(top_apply _ g).trans hg⟩

abbrev stabilizer (a : Index ρ H) := (action ρ H).stabilizer a

theorem stable_at (a : Index ρ H) : StableOn ρ (stabilizer a) (part a) := by
  intro g hg v hv
  have h := moved a g hv
  change (action ρ H).act a g = a at hg
  rwa [hg] at h

omit [H.Normal] in
def restrict (hu : StableOn ρ H U) : LinearRight F H U where
  act g := (ρ.act g.val).restrict (fun x hx => hu g.val g.property x hx)
  act_one x := Subtype.ext (ρ.act_one x.val)
  act_mul g h x := Subtype.ext (ρ.act_mul g.val h.val x.val)

abbrev localAction (a : Index ρ H) := restrict (stable_at a)

theorem local_simple (hs : ρ.Simple) (a : Index ρ H) : (localAction a).Simple :=
  ρ.simple_part (normalized ρ H) a hs rfl _ (fun _ _ => rfl)

theorem finite_commutant (ρ : LinearRight F G V) (H : Subgroup G) [Finite V] :
    Finite (ρ.intertwiners H) := by
  have : Finite (End F V) := Finite.of_injective (fun T : End F V => (T : V → V))
    (fun _ _ h => LinearMap.ext (congrFun h))
  infer_instance

theorem finite_index (ρ : LinearRight F G V) (H : Subgroup G) [Finite V] :
    Finite (Index ρ H) := by
  have := finite_commutant ρ H
  infer_instance

theorem nonempty (ρ : LinearRight F G V) (H : Subgroup G) [Finite V] [Nontrivial V] :
    Nonempty (Index ρ H) := by
  by_contra h
  have : IsEmpty (Index ρ H) := not_nonempty_iff.mp h
  have := finite_commutant ρ H
  have ht := parts_span (ρ.intertwiners H)
  rw [iSup_of_empty] at ht
  exact bot_ne_top ht

end GI.Abelian.Types
