module

public import GIMachine.Auxiliary.SingleExponential.Central.Input
public import Isomorphism.SingleExponential.Auxiliary.Central.Canonical

@[expose] public section

/-!
# Canonical lift queries on arbitrary projective inputs

Generator matrices may use any scalar choices. Normalize them before
the labelled sift. Every later multiplication or inversion restores
the same pivot, making each matrix a function of its label.
-/

noncomputable section

namespace GI.RAM.Auxiliary.SingleExponential.Lifts

open Formula First First.Image GI.Faithful GI.RAM.Quartic
open GI.Auxiliary.SingleExponential GI.FiniteAlgebra GI.Auxiliary.Projection GI.Position.Batches
open Elimination Module ExtensionRows

namespace Input

variable {α : Type} {Γ : Formula.Context α} {q : α → Input}

namespace Evaluation

variable (h : Native.Visible Γ (fun i => (q i).x))

include h

theorem matched (g : ∀ i, (q i).v.G) (u : ∀ i, (RowEnd (q i).K.F (q i).x.V)ˣ)
    (hg : ∀ i, Model.Matches (q i).ρ (g i) (u i))
    (hu : Word Γ (fun i => (q i).x.op (u i))) :
    Word Γ (fun i => (q i).evaluation.tag (g i)) :=
  (h.canonical (fun i => (q i).positive) u hu).congr fun i =>
    congrArg (q i).x.op (Central.canonical _ _ _ _ (q i).one _ (hg i))

theorem operations (hd : Num Γ (fun i => (q i).v.n)) :
    Evaluate.Operations Γ (fun i => (q i).evaluation) := by
  have a := h.liftSpace (fun i => (q i).positive)
  refine ⟨hd,a.opCap,a.opOne.congr (fun i => congrArg (q i).x.op (q i).choice.one.symm),?_,?_⟩
  · intro β Δ e r hr g t hg ht
    exact matched (q := fun j => q (e j)) (h.pull (Δ := Δ) e r hr)
      (fun j => g j * t j) _ (fun j =>
        ((q (e j)).choice.valid _).mul ((q (e j)).choice.valid _))
      ((a.pull (Δ := Δ) e r hr).opMul (fun j => (q (e j)).choice.matrix (g j))
        (fun j => (q (e j)).choice.matrix (t j)) hg ht)
  intro β Δ e r hr g hg
  exact matched (q := fun j => q (e j)) (h.pull (Δ := Δ) e r hr)
    (fun j => (g j)⁻¹) _ (fun j => Model.Matches.inv (q (e j)).one ((q (e j)).choice.valid _))
    ((a.pull (Δ := Δ) e r hr).opInv (fun j => (q (e j)).choice.matrix (g j)) hg)

end Evaluation

structure Ready (Γ : Formula.Context α) (q : α → Input) : Prop where
  native : Native.Visible Γ (fun i => (q i).x)
  degree : Num Γ (fun i => (q i).v.n)
  generators : ∃ s : ∀ i, List (q i).v.G, (∀ i, listGroup (s i) = ⊤) ∧
    Evaluate.Tagged Γ (fun i => (q i).evaluation) s

theorem ready (h : Native.Visible Γ (fun i => (q i).x))
    (hd : Num Γ (fun i => (q i).v.n)) (s : ∀ i, List (q i).v.G)
    (hs : ∀ i, listGroup (s i) = ⊤) (hl : PermList Γ (fun i => (s i).map (q i).v.act))
    (u : ∀ i, Fin (s i).length → (RowEnd (q i).K.F (q i).x.V)ˣ)
    (hu : ∀ i j, Model.Matches (q i).ρ ((s i).get j) (u i j))
    (hm : Word (Γ.bindFin fun i => (s i).length)
      (fun z => (q z.1).x.op (u z.1 z.2))) : Ready Γ q := by
  refine ⟨h,hd,s,hs,Evaluate.Tagged.make hl ?_⟩
  let m := fun i => (s i).length
  exact Evaluation.matched (q := fun z : Σ i, Fin (m i) => q z.1)
    (h.liftFin m) (fun z => (s z.1).get z.2) (fun z => u z.1 z.2)
    (fun z => hu z.1 z.2) hm

namespace Ready

variable (h : Ready Γ q)

include h

theorem pull {β : Type} {Δ : Formula.Context β} (e : β → α) (r : Γ.Key → Δ.Key)
    (hr : ∀ k i, Δ.val (r k) i = Γ.val k (e i)) :
    Ready Δ (fun i => q (e i)) := by
  obtain ⟨s,hs,hl⟩ := h.generators
  exact ⟨h.native.pull e r hr,h.degree.pull e r hr,fun i => s (e i),
    fun i => hs (e i),hl.pull e r hr⟩

theorem liftFin (n : α → ℕ) : Ready (Γ.bindFin n) (fun z => q z.1) :=
  h.pull Sigma.fst some (fun _ _ => rfl)

theorem space : Lifts.Visible Γ (fun i => (q i).x.liftSpace (q i).positive) :=
  h.native.liftSpace (fun i => (q i).positive)

theorem choice (g : ∀ i, (q i).v.G) (hg : Scan.Table Γ (fun i => (q i).v.act (g i))) :
    Word Γ (fun i => (q i).x.op ((q i).choice.matrix (g i))) := by
  obtain ⟨s,hs,hl⟩ := h.generators
  exact Evaluate.evaluate (Evaluation.operations (q := q) h.native h.degree) hl hs g hg

end Ready

end Input

end GI.RAM.Auxiliary.SingleExponential.Lifts
