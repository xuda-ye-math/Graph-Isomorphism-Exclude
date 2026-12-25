module

public import Isomorphism.LogSquared.CoordinateRAM.PointSectionChoice

@[expose] public section

/-! # Locate the section at the destination position of a generator -/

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

variable (a : PointBoard)

theorem at_site (v : a.Site) (i : a.I) (hi : i = a.shade v) (b : a.A.locals i) :
    ∃ j : Fin (a.span v), a.entry ⟨v,j⟩ = (a.D.encode i (a.D.pick i b)).val ∧
      a.value ⟨v,j⟩ = b.val ∧ ∀ k : Fin (a.span v), k.val < j.val → a.value ⟨v,k⟩ ≠ b.val := by
  subst i
  obtain ⟨r,e,g,f⟩ := a.first_encoded (a.shade v) b
  refine ⟨r.cast (a.coverLength v).symm,e,?_,?_⟩
  · rw [← a.read_entry]
    exact g
  · intro k hk
    rw [← a.read_entry]
    exact f (k.cast (a.coverLength v)) hk

theorem section_first (g : a.A.ambient) (u v : a.Site) (h : a.follows g u v) :
    ∃ j : Fin (a.span v), a.entry ⟨v,j⟩ = (a.D.sectionAt g).val.base (a.axis u) ∧
      a.multiplies g (a.unitCell u) ⟨v,j⟩ ∧ ∀ k : Fin (a.span v), k.val < j.val →
        ¬ a.multiplies g (a.unitCell u) ⟨v,k⟩ := by
  obtain ⟨j,e,f,r⟩ := a.at_site v _ (a.sameColor g h)
    ⟨g.val.base (a.axis u),a.A.local_mem g _⟩
  refine ⟨j,e,?_,?_⟩
  · rw [multiplies,unit_value,one_mul]
    exact f.symm
  · intro k hk eq
    rw [multiplies,unit_value,one_mul] at eq
    exact r k hk eq.symm

theorem CoverTests.sectionRow (h : CoverTests Γ x)
    (g : ∀ i, (x i).A.ambient) (hg : Indexed Γ x g)
    (u v : ∀ i, (x i).Site) (hu : Num Γ (fun i => (u i).val))
    (hv : Num Γ (fun i => (v i).val)) (f : ∀ i, (x i).follows (g i) (u i) (v i)) :
    ∃ j : ∀ i, Fin ((x i).span (v i)), Num Γ (fun i => (j i).val) ∧
      ∀ i, (x i).entry ⟨v i,j i⟩ = ((x i).D.sectionAt (g i)).val.base ((x i).axis (u i)) := by
  choose j e hit miss using fun i => (x i).section_first (g i) _ _ (f i)
  let n := fun i => (x i).span (v i)
  have hn : Num Γ n := h.spans (e := id) ⟨id,fun _ _ => rfl⟩ v hv
  have inc : Inclusion Γ (Γ.bindFin n) Sigma.fst := ⟨some,fun _ _ => rfl⟩
  have t := h.localProduct inc _ (hg.pull inc) _
    (fun z => ⟨v z.1,z.2⟩) ((h.unit u hu).pull inc)
    ⟨hv.liftFin n,Num.finIndex Γ n⟩ (fun z => f z.1)
  exact ⟨j,firstFin (p := fun i k => (x i).multiplies (g i) ((x i).unitCell (u i))
    ⟨v i,k⟩) hn t j hit miss,e⟩

end PointBoard

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
