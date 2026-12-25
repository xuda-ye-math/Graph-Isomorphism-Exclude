module

public import Isomorphism.SingleExponential.Auxiliary.Operators.Paths.NonuniformWalk
public import Isomorphism.SingleExponential.Auxiliary.Components.Common.Spaces
public import Isomorphism.SingleExponential.Auxiliary.Basis.Blocks

@[expose] public section

/-!
# The unit test of an arrival family

Use a single reference arrival. The equalizer and the inhomogeneous test
space are intersections of kernels of differences from its map, without
and with the weight on the right. The common unit test then supplies the
prescribed left coefficient.
-/

set_option autoImplicit false

namespace GI.RAM.Auxiliary.SingleExponential.Operators.Paths.Nonuniform

open GI.Auxiliary.Residue GI.Auxiliary.SingleExponential.Components
open GI.Auxiliary.SingleExponential.Operators.Paths
open GI.Auxiliary.SingleExponential.Recursion GI.Position.Batches Module
open Formula First First.Image GI.Faithful GI.RAM.Quartic GI.FiniteAlgebra
open Double First.Quartic.Inflation First.Affine.Chart BasisRAM Ideals Aggregate Covering
open GI.RAM.Auxiliary.SingleExponential.Components GI.Sift

noncomputable section

section Linear

variable {α : Type} {Γ : Context α} {p m n c : α → ℕ}
    [∀ i, Fact (p i).Prime] {A B : α → Type}
    [∀ i, Ring (A i)] [∀ i, Algebra (ZMod (p i)) (A i)]
    [∀ i, Ring (B i)] [∀ i, Algebra (ZMod (p i)) (B i)]
    {b : ∀ i, Basis (Fin (m i)) (ZMod (p i)) (A i)}
    {d : ∀ i, Basis (Fin (n i)) (ZMod (p i)) (B i)}

theorem kernel {f : ∀ i, A i →ₗ[ZMod (p i)] B i} (h : BasisRAM.Map Γ b d f) :
    Subbasis Γ b (fun i => LinearMap.ker (f i)) := by
  refine matching h (h.sub h) _ fun i => ?_
  simp only [sub_self, LinearMap.range_zero]
  rfl

theorem agreement (hn : Num Γ c) (hc : ∀ i, 0 < c i)
    {L : α → Type} (e : ∀ i, Fin (c i) ≃ L i)
    (f : ∀ i, L i → A i →ₗ[ZMod (p i)] B i)
    (h : ∀ {β : Type} {Δ : Context β} {u : β → α}, Inclusion Γ Δ u →
      ∀ j : ∀ i, Fin (c (u i)), Num Δ (fun i => (j i).val) →
        BasisRAM.Map Δ (fun i => b (u i)) (fun i => d (u i)) (fun i => f (u i) (e (u i) (j i))))
    (S : ∀ i, Submodule (ZMod (p i)) (A i))
    (eq : ∀ i x, x ∈ S i ↔ ∀ j k, f i j x = f i k x) :
    Subbasis Γ b S := by
  let z := fun i => e i ⟨0, hc i⟩
  let K := fun i j => LinearMap.ker (f i (e i j) - f i (z i))
  have he : S = fun i => ⨅ j, K i j := by
    funext i
    ext x
    rw [Submodule.mem_iInf, eq]
    simp only [K, LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero]
    refine ⟨fun w _ => w _ _, ?_⟩
    intro w j k
    obtain ⟨j, rfl⟩ := (e i).surjective j
    obtain ⟨k, rfl⟩ := (e i).surjective k
    exact (w j).trans (w k).symm
  rw [he]
  have base := h (u := id) (Δ := Γ) ⟨id,fun _ _ => rfl⟩
    (fun i => ⟨0, hc i⟩) (Num.const Γ 0)
  refine CommonRAM.meet (S := K) base.source hn ?_
  intro β Δ u inc j hj
  exact kernel ((h inc j hj).sub (base.weaken inc))

end Linear

variable {α β : Type} {Γ : Context α} {Δ : Context β} {r : α → Row}

namespace Seen

variable (h : Seen Γ r)
include h

theorem equalizer :
    Subbasis Γ (fun i => (r i).vb.2) (fun i => ((r i).D.equalizer (r i).n
      (r i).v (r i).u).toSubmodule) := by
  refine agreement (d := fun i => (r i).ub.2) h.count (fun i => (r i).pos)
    (fun i => (r i).options) (fun i s => ((r i).D.arc s).map.toLinearMap)
    ?_ _ (fun _ _ => Iff.rfl)
  intro β Δ e inc j hj
  exact (h.weaken inc).arc _ ((h.weaken inc).option j hj)

variable (t : Bool) (g : ∀ i, (r i).a.G) (hg : Scan.Table Γ (fun i => (r i).q.u (g i)))
include hg

theorem testSpace :
    Subbasis Γ (fun i => (r i).vb.2) (fun i => pairSolSpace (r i).N (r i).D (r i).n
      (r i).v (r i).u t (g i)) := by
  refine agreement (d := fun i => (r i).ub.2) h.count (fun i => (r i).pos)
    (fun i => (r i).options) (fun i s =>
      (LinearMap.mulRight (ZMod (r i).a.p) (((r i).D.arc s).cost t (g i)).val).comp
        ((r i).D.arc s).map.toLinearMap)
    ?_ _ (fun _ _ => Iff.rfl)
  intro β Δ e inc j hj
  have v := h.weaken inc
  let z := fun i => (r (e i)).options (j i)
  have hz := v.option j hj
  have w := v.cost z hz t (fun i => g (e i)) (Word.weaken hg inc)
  exact (v.arc z hz).thenMap (CommonRAM.rightMult v.ub _ w)

theorem test :
    Word Γ (fun i => unitCode (r i).vb.2 (pairFind (r i).N (r i).D (r i).n
      (r i).v (r i).u (r i).vb.2 t (g i))) :=
  CommonRAM.run h.vb h.equalizer (h.testSpace t g hg)

theorem passes :
    Num Γ (fun i => bit (g i ∈ (r i).D.pairSolutions (r i).n (r i).v (r i).u t)) :=
  (present (h.test t g hg)).congr fun i =>
    congrArg bit (propext (pairFind_isSome (r i).N (r i).D (r i).n
      (r i).nonempty (r i).vb.2 t (g i)))

end Seen

end

end GI.RAM.Auxiliary.SingleExponential.Operators.Paths.Nonuniform
