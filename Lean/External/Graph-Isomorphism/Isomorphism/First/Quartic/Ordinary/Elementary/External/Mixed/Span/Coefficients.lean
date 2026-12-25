module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Span.Matrix
public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Units.Input
public import GIMachine.Quartic.Affine.Nonunit.Embedding
public import GIMachine.Quartic.Affine.Operators.Full

@[expose] public section

/-!
# Recovering coefficient multiplication from a faithful action
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.Span

open Formula Image GI.Position.Equalizer GI.RAM.Quartic
open GI.Faithful GI.Position.Batches.Mixed GI.Primitive Module
open GI.FiniteAlgebra (Coordinates)


open GI.RAM.First.Quartic.Inflation.Affine.Mixed.Prime
open GI.Position.Batches GI.RAM.Quartic.Elimination

open GI.RAM.Quartic.Nonunit
open GI.FiniteAlgebra
open MulOpposite


section

variable {α : Type} {Γ : Formula.Context α} {p m : α → ℕ} [∀ i, Fact (p i).Prime]
    {V : α → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module (ZMod (p i)) (V i)]
    [∀ i, FiniteDimensional (ZMod (p i)) (V i)]
    {A : α → Type} [∀ i, Ring (A i)] [∀ i, Algebra (ZMod (p i)) (A i)]
    (c : ∀ i, Coordinates (ZMod (p i)) (V i)) (a : ∀ i, Basis (Fin (m i)) (ZMod (p i)) (A i))
    (ρ : ∀ i, A i →ₐ[ZMod (p i)] End (ZMod (p i)) (V i))
    (hp : Num Γ p) (hm : Num Γ m)
    (hc : Num Γ (fun i => (c i).tests.length))
    (hx : Word Γ (fun i => Elimination.rows (c i).tests (c i).gens))
    (he : Word Γ (fun i => Elimination.rows (c i).endomorphisms.tests
      ((Coordinates.fromBasis (a i)).gens.map (ρ i))))

include hp hm hc hx he

theorem multiply (u : ∀ i, A i) (v : ∀ i, V i)
    (hu : Word Γ (fun i => Elimination.row (Coordinates.fromBasis (a i)).tests (u i)))
    (hv : Word Γ (fun i => Elimination.row (c i).tests (v i))) :
    Word Γ (fun i => Elimination.row (c i).tests (ρ i (u i) (v i))) := by
  have hi := Operators.Full.identity (p := p) (V := V) c hc hx
  have hd := Elimination.width hi
  have hu' := Nonunit.push (fun i => (ρ i).toLinearMap) (fun i => (c i).endomorphisms)
    a hp hd hm he u hu
  exact Operators.Full.apply_op (p := p) (V := V) c (fun i => ρ i (u i)) hp hc hx hu' v hv

theorem algebra (hf : ∀ i, Function.Injective (ρ i)) : Nonunit.Visible Γ a := by
  let d := fun i => (c i).endomorphisms
  let T := fun i => (ρ i).toLinearMap
  have hi := Operators.Full.identity (p := p) (V := V) c hc hx
  have hd : Num Γ (fun i => (d i).tests.length) := Elimination.width hi
  refine ⟨hp,hm,?_,?_⟩
  · exact Nonunit.pull T d a hp hd hm he hf (fun _ => 1)
      (hi.congr fun i => congrArg (Elimination.row (d i).tests) (map_one (ρ i)).symm)
  · intro β Δ e inc u v hu hv
    let d' := fun z => d (e z)
    let T' := fun z => T (e z)
    let a' := fun z => a (e z)
    have embed := Nonunit.push T' d' a' (hp.weaken inc) (hd.weaken inc)
      (hm.weaken inc) (he.weaken inc)
    have prod := Operators.Full.product (p := fun z => p (e z)) (V := fun z => V (e z))
      (fun z => c (e z)) (fun z => ρ (e z) (u z)) (fun z => ρ (e z) (v z))
      (hp.weaken inc) (hc.weaken inc) (hx.weaken inc) (embed u hu) (embed v hv)
    exact Nonunit.pull T' d' a' (hp.weaken inc) (hd.weaken inc) (hm.weaken inc)
      (he.weaken inc) (fun z => hf (e z)) (fun z => u z * v z)
      (prod.congr fun z => congrArg (Elimination.row (d' z).tests) (map_mul (ρ (e z)) _ _).symm)

end

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.Span

