module

public import GIReduce.LogSquared.Positions.TreePassiveChild

@[expose] public section

/-!
# Carry local actions through subgroup embeddings without extending the projective action
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Passive
open GI.FiniteAlgebra Module
variable {I Y H : Type} [Group H] {T : I → Type} [∀ i, Group (T i)]

/-- Only individual labels carry the linear actions used for frame tests.
The cyclic comparison itself acts on the embedded subgroup. -/
structure Local (T : I → Type) [∀ i, Group (T i)] where
  E : I → Type
  V : I → Type
  [field : ∀ i, Field (E i)]
  [add : ∀ i, AddCommGroup (V i)]
  [module : ∀ i, Module (E i) (V i)]
  [dim : ∀ i, Module.Finite (E i) (V i)]
  act : ∀ i, LinearRight (E i) (T i) (V i)
  central : ∀ i g, (∀ v, (act i).act g v = v) → g ∈ Subgroup.center (T i)

attribute [instance] Local.field Local.add Local.module Local.dim

variable (L : Local T) (φ : H →* Full T Y)

def label (i : I) : H →* T i := (Pi.evalMonoidHom T i).comp ((MonoidHom.fst _ _).comp φ)

def perm := RightAction.ofPerm ((MonoidHom.snd _ _).comp φ)

def named : Named H I where
  E := L.E
  V := L.V
  action i := (L.act i).comap (label φ i)

theorem labeled (hi : Function.Injective φ) : Labels (named L φ) (perm φ).toPerm (label φ) := by
  constructor
  · intro g hg hf
    rw [perm,RightAction.toPerm_ofPerm] at hg
    apply hi
    rw [map_one]
    exact Prod.ext (funext hf) hg
  · exact fun i g h => L.central i (label φ i g) h

theorem through : Through (named L φ) (label φ) :=
  through_of_actions _ _ L.act (fun _ _ _ => rfl)

def restrictLabels (B : Finset I) : Local (fun i : Remaining B => T i.val) where
  E i := L.E i.val
  V i := L.V i.val
  act i := L.act i.val
  central i := L.central i.val

end Passive

end Mixed
end GI.LogSquared.Positions
end

