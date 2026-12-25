module

public import Isomorphism.SingleExponential.Affine.Principal.Action

@[expose] public section

/-!
# The principal comparison on the shared auxiliary wire

The ambient and faithful generator tables have the same order.
The action uses the natural retained letters, while each side of
the subspace comparison uses the operator elimination basis.
-/

noncomputable section
namespace GI.RAM.First.Quartic.Inflation.Affine.Merged

open Formula Image GI.Faithful GI.Vector.Affine GI.FiniteAlgebra
open GI.RAM.Quartic GI.RAM.Auxiliary.SingleExponential
open scoped GI.Auxiliary.Scalar

def question {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {M : GI.Vector.Affine.Frame.{0,0} p P d} (C : M.LetterCover) (v w : M.V) :
    GI.RAM.Auxiliary.SingleExponential.Job where
  p := p
  G := C.letters.Product
  X := Fin C.count
  V := M.action.operators
  C := ZMod p
  q := C.auxiliary v w
  n := C.count
  u := letters C
  faithful := faithful C

variable {α : Type} {Γ : Context α} {p d m : α → ℕ} [∀ a, Fact (p a).Prime]
    {P : α → Type} [∀ a, Fintype (P a)] [∀ a, DecidableEq (P a)]
    {M : ∀ a, GI.Vector.Affine.Frame.{0,0,0} (p a) (P a) (d a)}
    {u : ∀ a, (M a).G →* Perm (m a)} {x : ∀ a, GI.Vector.Affine.Job (M a)}
    {C : ∀ a, (M a).LetterCover} {b : α → ℕ}

theorem access (h : Data Γ u x) (view : ∀ a, Descent.View (M a) (u a))
    (hc : Principal.Covered Γ u C) (v w : ∀ a, (M a).V)
    (hv : Word Γ (fun a => Elimination.row (M a).coords.tests (v a)))
    (hw : Word Γ (fun a => Elimination.row (M a).coords.tests (w a)))
    (hb : Num Γ b) (hf : ∀ a, 2^(C a).count ≤ b a) :
    Access Γ (fun a => question (C a) (v a) (w a)) := by
  have hg : PermList Γ (fun a => (C a).input.generators.map (letters (C a))) := by
    apply Word.congr hc.letters
    intro a
    exact congrArg (Codec.permutation _).list.put
      (List.map_congr_left (fun g _ => (letters_apply (C a) g).symm))
  refine ⟨hc.count,hc.count.congr (fun a => (Fintype.card_fin _).symm),
    ⟨b,hb,fun i => ?_⟩,hg,?_,Scalar.visible h.prime,h.opDimension,?_,?_,?_,?_⟩
  · change 2^Fintype.card (Fin (C i).count) ≤ _
    rw [Fintype.card_fin]
    exact hf i
  · exact Word.congr hg fun a =>
      (Scalar.ordered (C a).input.generators (letters (C a))).symm
  · exact h.toBasisRows (fun a => (M a).annRows (v a)) (Annihilator.rows h v hv)
  · exact h.toBasisRows (fun a => (M a).annRows (w a)) (Annihilator.rows h w hw)
  · intro β Δ e k hr r s _ hs
    exact Scalar.coefficient (V := fun i => (M (e i)).action.operators)
      (n := fun i => (M (e i)).opData.dimension) (fun i => (M (e i)).opBasis) r s
      (h.prime.pull e k hr) (h.opDimension.pull e k hr) hs
  · intro β Δ e k hr g s hg hs
    exact operator_action (h.pull e k hr) (fun i => view (e i)) (hc.pull e k hr) g s hg hs

theorem via_auxiliary (aux : GI.RAM.Auxiliary.SingleExponential.Solver) (ha : Physical aux) :
    VisibleAt (GI.Vector.Affine.Frame.LetterCover.viaAuxiliary aux) (fun m => 2^m) := by
  intro α Γ p d m hp P hP hP' M u x C b h view hc v w hv hw hb hf
  exact ha (access h view hc v w hv hw hb hf)

end GI.RAM.First.Quartic.Inflation.Affine.Merged
