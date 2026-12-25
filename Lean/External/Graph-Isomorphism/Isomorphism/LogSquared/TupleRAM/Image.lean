module

public import Isomorphism.LogSquared.TupleRAM.Columns
public import Isomorphism.LogSquared.MatchRAM.Fibers

@[expose] public section

/-! # Images of the membership columns under the decoded surjection -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.TuplePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open GI.LogSquared.Models

variable {α : Type} {Γ : Formula.Context α}

open ModelPlay Star.Residual GI.RAM.Quartic
variable {q : α → Quest} {xs : ∀ i, List (q i).X} {g : ∀ i, (q i).d.G}

open MatchPlay ModelPlay Star.Residual CosetPlay
variable {a : α → Deck} {φ : ∀ i, (q i).d.G →* (a i).G}

structure Mapped (Γ : Formula.Context α) (q : α → Quest)
    (a : α → Deck) (φ : ∀ i, (q i).d.G →* (a i).G) : Prop where
  tests : Available Γ q
  target : Ready Γ a
  images : Mark (Γ.bindFin fun i => (q i).d.n) (fun z => a z.1)
    (fun z => φ z.1 ((q z.1).d.rows.get z.2))

namespace Mapped
variable (w : Mapped Γ q a φ)
include w

theorem pull {β : Type} {Δ : Formula.Context β} {e : β → α} (inc : Inclusion Γ Δ e) :
    Mapped Δ (fun z => q (e z)) (fun z => a (e z)) (fun z => φ (e z)) := by
  refine ⟨w.tests.pull inc,⟨w.target.size.weaken inc,?_⟩,?_⟩
  · exact Word.weaken (Γ := Γ) w.target.rows inc
  exact Word.weaken (Γ := Γ.bindFin fun i => (q i).d.n) w.images
    (Δ := Δ.bindFin fun z => (q (e z)).d.n) (e := fun z => ⟨e z.1,z.2⟩)
    ⟨Option.map inc.port,by rintro (_|j) z; rfl; exact inc.value j z.1⟩

theorem lift (n : α → ℕ) :
    Mapped (Γ.bindFin n) (fun z => q z.1) (fun z => a z.1) (fun z => φ z.1) :=
  w.pull (e := Sigma.fst) ⟨some,fun _ _ => rfl⟩

theorem mem {S : ∀ i, Subgroup (q i).d.G} (c : Column Γ q S)
    {y : ∀ i, (a i).G} (h : Mark Γ a y) :
    Num Γ (fun i => bit (y i ∈ (S i).map (φ i))) := by
  let n := fun i => (q i).d.n
  have t := w.images.eq (h.lift n) (w.target.lift n)
  have r := First.Affine.Chart.Letters.every (l := fun i => (q i).d.rows)
    (p := fun i x => ¬ (x ∈ S i ∧ φ i x = y i)) w.tests.order (bit_not (bit_and c t))
  apply (bit_not r).congr
  intro i
  apply congrArg bit
  apply propext
  simp only [not_forall,not_not,Subgroup.mem_map]
  exact ⟨fun ⟨x,_,h,e⟩ => ⟨x,h,e⟩,fun ⟨x,h,e⟩ => ⟨x,(q i).d.table.all _,h,e⟩⟩

end Mapped

end GI.LogSquared.Wide.Wire.TuplePlay
end
