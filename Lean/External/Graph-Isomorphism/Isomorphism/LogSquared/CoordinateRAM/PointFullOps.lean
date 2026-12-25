module

public import Isomorphism.LogSquared.CoordinateRAM.PointFullValue

@[expose] public section

/-! # Locate the unit of each covering group by its unique idempotent -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.LogSquared.Coordinates GI.Position.Batches.Mixed
open GI.FiniteAlgebra GI.FiniteAlgebra.Transport
open GI.RAM.First.Quartic.Inflation.Affine.Mixed

namespace PointBoard
variable {x : α → PointBoard}

def CoverProduct (Γ : Formula.Context α) (x : α → PointBoard) : Prop :=
  ∀ c d f : ∀ i, (x i).Cell, Located Γ x c → Located Γ x d → Located Γ x f →
    (∀ i, (x i).shade (c i).1 = (x i).shade (d i).1) →
    (∀ i, (x i).shade (c i).1 = (x i).shade (f i).1) →
    Num Γ (fun i => bit ((x i).entry (c i) * (x i).entry (d i) = (x i).entry (f i)))

structure CoverTests (Γ : Formula.Context α) (x : α → PointBoard) : Prop extends LocalTests Γ x where
  product : ∀ {β : Type} {Δ : Formula.Context β} {e : β → α}, Inclusion Γ Δ e →
    CoverProduct Δ (fun i => x (e i))

theorem CoverTests.pull (h : CoverTests Γ x)
    {β : Type} {Δ : Formula.Context β} {e : β → α} (inc : Inclusion Γ Δ e) :
    CoverTests Δ (fun i => x (e i)) where
  toLengths := h.toLengths.pull inc
  outer {_} {_} {f} j := h.outer (e := e ∘ f)
    ⟨j.port ∘ inc.port,fun k i => (j.value (inc.port k) i).trans (inc.value k (f i))⟩
  localProduct {_} {_} {f} j := h.localProduct (e := e ∘ f)
    ⟨j.port ∘ inc.port,fun k i => (j.value (inc.port k) i).trans (inc.value k (f i))⟩
  product {_} {_} {f} j := h.product (e := e ∘ f)
    ⟨j.port ∘ inc.port,fun k i => (j.value (inc.port k) i).trans (inc.value k (f i))⟩

theorem CoverTests.mul (h : CoverTests Γ x) : CoverProduct Γ x :=
  h.product (e := id) ⟨id,fun _ _ => rfl⟩

variable (a : PointBoard)

def unitCell (j : a.Site) : a.Cell := ⟨j,(a.entry_full j).choose⟩

theorem unit_entry (j : a.Site) : a.entry (a.unitCell j) = 1 := (a.entry_full j).choose_spec

theorem unit_value (j : a.Site) : a.value (a.unitCell j) = 1 := by
  rw [← a.read_entry,a.unit_entry,map_one]

theorem idempotent (j : a.Site) (k : Fin (a.span j)) :
    a.entry ⟨j,k⟩ * a.entry ⟨j,k⟩ = a.entry ⟨j,k⟩ ↔ k.val = (a.unitCell j).2.val := by
  rw [← a.eq_entry (c := ⟨j,k⟩) (d := a.unitCell j) rfl,a.unit_entry]
  constructor
  · intro h
    exact mul_left_cancel (h.trans (mul_one _).symm)
  · intro h
    rw [h,one_mul]

theorem CoverTests.unit (h : CoverTests Γ x)
    (j : ∀ i, (x i).Site) (hj : Num Γ (fun i => (j i).val)) :
    Located Γ x (fun i => (x i).unitCell (j i)) := by
  let n := fun i => (x i).span (j i)
  have hn : Num Γ n := h.spans (e := id) ⟨id,fun _ _ => rfl⟩ j hj
  let c := fun z : Σ i, Fin (n i) => (⟨j z.1,z.2⟩ : (x z.1).Cell)
  have hc : Located (Γ.bindFin n) (fun z => x z.1) c :=
    ⟨hj.liftFin n,Num.finIndex Γ n⟩
  have t := h.product (Δ := Γ.bindFin n) (e := Sigma.fst) ⟨some,fun _ _ => rfl⟩
    c c c hc hc hc (fun _ => rfl) (fun _ => rfl)
  exact ⟨hj,Solvable.uniqueValue hn (fun i => ((x i).unitCell (j i)).2.isLt)
    (t.congr fun z => congrArg bit (propext ((x z.1).idempotent _ _)))⟩

end PointBoard

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
