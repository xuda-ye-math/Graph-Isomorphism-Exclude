module

public import Isomorphism.SingleExponential.Auxiliary.Site.Domain

@[expose] public section

/-!
# Scalar tests for masked generators

Over the prime field, a row operator of an invertible action is
scalar exactly when it lies in the span of the identity. This
criterion also works on the zero space.
-/

noncomputable section

namespace GI.RAM.Auxiliary.SingleExponential.Double.Site

open Formula First First.Image GI.Faithful GI.RAM.Quartic
open GI.Auxiliary.SingleExponential GI.FiniteAlgebra Module MulOpposite
open GI.Auxiliary.SingleExponential.Recursion GI.Auxiliary.SingleExponential.Model
open GI.Position.Batches GI.Auxiliary.Projection BasisRAM
open scoped GI.RAM.Auxiliary.SingleExponential.Double.Job

open First.Quartic.Inflation Affine.Mixed First.Quartic.LabelScheme
open Adaptive TreeWire

theorem scalar_iff {F V G : Type*} [Field F] [AddCommGroup V] [Module F V] [Group G]
    (ρ : ProjectiveRight F G V) (g : G) :
    (rowUnit (ρ.act g)).val ∈ rowSpan F [(1 : RowEnd F V)] ↔ g ∈ scalars ρ := by
  rw [rowSpan,show {x | x ∈ [(1 : RowEnd F V)]} = ({1} : Set (RowEnd F V)) by ext; simp,
    Submodule.mem_span_singleton]
  constructor
  · rintro ⟨c,hc⟩
    have h (x : V) : ρ.act g x = c • x :=
      congrArg (fun t : RowEnd F V => t.unop x) hc.symm
    by_cases hz : c = 0
    · have e (x : V) : x = 0 := by
        obtain ⟨y,rfl⟩ := (ρ.act g).surjective x
        rw [h,hz,zero_smul]
      exact ⟨1,fun x => (e _).trans (e _).symm⟩
    exact ⟨Units.mk0 c hz,h⟩
  rintro ⟨u,hu⟩
  exact ⟨u.val,row_ext fun x => (hu x).symm⟩

variable {α β : Type} {Γ : Formula.Context α} {Δ : Formula.Context β} {w : α → Site}
    {k : α → ℕ} {d : ∀ i, Forest.Display (w i).x (Fin (k i))}
    {r : ∀ i, Finset (Fin (k i))}

theorem one_domain (a : DomainWire.Listed Γ d) (j : ∀ i, Fin (k i))
    (hj : Num Γ (fun i => (j i).val)) : Shown Γ d (fun i => {j i}) := by
  apply (DomainWire.Listed.get a j hj).congr
  intro i
  simp only [Forest.Display.domain,Finset.singleton_biUnion]

namespace Visible

variable (h : Visible Γ w)
include h

theorem count : Num Γ (fun i => (w i).x.localList.length) :=
  Atom.Probe.count (l := fun i => (w i).x.localList) (f := fun i => (w i).u) h.labels

theorem entries :
    Scan.Table (Γ.bindFin fun i => (w i).x.localList.length)
      (fun z => (w z.1).u ((w z.1).x.localList.get z.2)) :=
  Atom.Probe.entries (l := fun i => (w i).x.localList) (f := fun i => (w i).u)
    h.labels h.display.degree

theorem scalar (g : ∀ i, (w i).x.K) (hg : Scan.Table Γ (fun i => (w i).u (g i))) :
    Num Γ (fun i => bit (g i ∈ scalars (w i).localPair.D.action)) := by
  apply (Elimination.member (fun i => axes (rowEndBasis (w i).j.b))
    (fun _ => [1]) (fun i => ((w i).operator (g i)).val)
    h.space.prime (Elimination.singleton h.space.endRing.one) (h.action g hg)).congr
  exact fun i => congrArg bit (propext (scalar_iff _ _))

variable (v : Shown Γ d r)
include v

theorem masked :
    Scan.Table (Γ.bindFin fun i => (w i).x.localList.length)
      (fun z => (w z.1).u ((d z.1).parts.mask (r z.1) ((w z.1).x.localList.get z.2)).val) :=
  Shown.mask (Shown.liftFin v (fun i => (w i).x.localList.length)) (fun z => (w z.1).x.localList.get z.2) h.entries

theorem all_scalar :
    Num Γ (fun i => bit ((d i).parts.block (r i) ≤ scalars (w i).localPair.D.action)) := by
  let l := fun i => (w i).x.localList
  let g := fun i j => ((d i).parts.mask (r i) ((l i).get j)).val
  have m := (h.liftFin (fun i => (l i).length)).scalar (fun z => g z.1 z.2) (h.masked v)
  apply (BasisRAM.allFin (P := fun i j => g i j ∈ scalars (w i).localPair.D.action) h.count m).congr
  intro i
  rw [all_scalar_iff (w i).localPair (d i).parts (r i) (l i) (w i).x.local_top]
  apply congrArg bit
  apply propext
  constructor
  · intro t a ha
    obtain ⟨j,rfl⟩ := List.mem_iff_get.mp ha
    exact t j
  exact fun t j => t _ (List.get_mem _ j)

end Visible

end GI.RAM.Auxiliary.SingleExponential.Double.Site
