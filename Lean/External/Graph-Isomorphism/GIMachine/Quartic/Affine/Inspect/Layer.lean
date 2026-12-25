module

public import GIMachine.Quartic.Affine.Inspect.Center
public import GIMachine.Quartic.Affine.Principal.Inspection

@[expose] public section

/-!
# Typed layer inspections

The original point numbering and the given normal subgroup travel with
a layer. Its label enumeration uses exactly the coordinates constructed by
the center routine, including the prescribed order of primitive labels.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Inspect

open Formula GI.Faithful GI.Vector.Affine GI.RAM.Quartic GI.FiniteAlgebra
open scoped IsMulCommutative

structure Layer where
  p : ℕ
  [prime : Fact p.Prime]
  d : ℕ
  P : Type
  [finite : Fintype P]
  [equal : DecidableEq P]
  M : GI.Vector.Affine.Frame.{0,0,0} p P d
  m : ℕ
  u : M.G →* Perm m
  view : Descent.View M u
  x : Job M
  l : List M.G
  [normal : (listGroup l).Normal]
  hs : M.action.Simple
  hn : 0 < M.dimension

attribute [instance] Layer.prime Layer.finite Layer.equal Layer.normal

namespace Layer

variable (z : Layer)

abbrev B := z.M.action.layerCenter (listGroup z.l)

abbrev c : Coordinates (ZMod z.p) z.B := z.M.centerData z.l

theorem hd : z.M.action.Normalizes z.B := z.M.action.layer_center_normal _

theorem hle : z.M.action.intertwiners ⊤ ≤ z.B :=
  z.M.action.layer_center_contains _ (z.M.commutant_field z.hs z.hn)

instance dec : DecidableEq z.B := z.c.decEq

instance reduced : IsReduced z.B := Frame.normalized_reduced z.hd z.hs z.hn

instance finiteCenter : Finite z.B := by
  have : Finite (Module.End (ZMod z.p) z.M.V) := Finite.of_injective
    (fun T : Module.End (ZMod z.p) z.M.V => (T : z.M.V → z.M.V)) LinearMap.coe_injective
  exact Finite.of_injective (fun x : z.B => x.val) Subtype.val_injective

instance nontrivial : Nontrivial z.B := by
  have := z.M.dimension_pos_iff.mp z.hn
  exact ⟨⟨0,1,fun he => zero_ne_one (α := Module.End (ZMod z.p) z.M.V)
    (congrArg (fun x : z.B => x.val) he)⟩⟩

instance enumeration : Fintype (Label z.B) := Solvable.labelType z.c

def central := Frame.centralTest z.hd z.c = true

def result := Principal.inspectCode z.u (z.M.inspectLayer z.l z.hs z.hn)

end Layer

structure Ready {α : Type} (Γ : Context α) (z : α → Layer) : Prop where
  data : Data Γ (M := fun a => (z a).M) (fun a => (z a).u) (fun a => (z a).x)
  list : Image.PermList Γ (fun a => (z a).l.map (z a).u)

namespace Ready

variable {α : Type} {Γ : Context α} {z : α → Layer} (h : Ready Γ z)

include h

theorem reindex {β : Type} (e : β → α) :
    Ready (Γ.reindex e) (fun b => z (e b)) :=
  ⟨h.data.reindex e,h.list.reindex e⟩

theorem visible : GI.RAM.Quartic.Inspect.Visible Γ (fun a => (z a).c) :=
  h.data.centerVisible (fun a => (z a).view) (fun a => (z a).l) h.list

end Ready

end GI.RAM.First.Quartic.Inflation.Affine.Inspect
