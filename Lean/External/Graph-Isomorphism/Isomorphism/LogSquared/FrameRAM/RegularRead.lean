module

public import Isomorphism.LogSquared.FrameRAM.RegularOrder

@[expose] public section

/-! # Read the site boundaries and passive tail from the ordered block lengths -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

namespace Node
open GI.RAM.First.Quartic.LabelScheme
open scoped _root_.Classical
open GI.LogSquared.Models GI.LogSquared.Wide.Wire.CoordinatePlay.PrefixRead
namespace RegularOrder
variable {I Y : α → Type} {T : ∀ i, I i → Type}
    {u : ∀ i, RegularOrder (T i) (Y i)}

structure Read (Γ : Formula.Context α) {I Y : α → Type} {T : ∀ i, I i → Type}
    (u : ∀ i, RegularOrder (T i) (Y i)) : Prop where
  count : Num Γ (fun i => (u i).sites.rows.length)
  back : Num Γ (fun i => (u i).tail.rows.length)
  size : ∀ {β : Type} {Δ : Formula.Context β} {e : β → α}, Inclusion Γ Δ e →
    ∀ j : ∀ i, Fin (u (e i)).sites.rows.length, Num Δ (fun i => (j i).val) →
      Num Δ (fun i => ((u (e i)).labels ((u (e i)).sites.rows.get (j i))).rows.length)

variable (h : Read Γ u)

theorem Read.pull {β : Type} {Δ : Formula.Context β} {e : β → α} (inc : Inclusion Γ Δ e)
    (h : Read Γ u) : Read Δ (fun i => u (e i)) := by
  refine ⟨h.count.weaken inc,h.back.weaken inc,?_⟩
  intro γ Ω g c
  exact h.size (e := e ∘ g) ⟨c.port ∘ inc.port,fun k z =>
    (c.value (inc.port k) z).trans (inc.value k (g z))⟩

include h
theorem Read.widths :
    Num (Γ.bindFin fun i => (u i).sites.rows.length)
      (fun z => ((u z.1).labels ((u z.1).sites.rows.get z.2)).rows.length) :=
  h.size (Δ := Γ.bindFin fun i => (u i).sites.rows.length) (e := Sigma.fst)
    ⟨some,fun _ _ => rfl⟩ Sigma.snd (Num.finIndex Γ (fun i => (u i).sites.rows.length))

theorem Read.front :
    Num Γ (fun i => (u i).front.rows.length) := by
  apply (h.count.sumFin (f := fun i j =>
    ((u i).labels ((u i).sites.rows.get j)).rows.length) h.widths).congr
  intro i
  simp only [RegularOrder.front, GI.LogSquared.Positions.Mixed.Chart.together,
    List.length_flatMap,List.length_map]
  rw [← Fin.sum_ofFn]
  simp only [List.get_eq_getElem]
  rw [List.ofFn_getElem_eq_map (u i).sites.rows
    (fun j => ((u i).labels j).rows.length)]

theorem Read.degree : Num Γ (fun i => (u i).degree) := h.front.add h.back

theorem Read.tailSlot (j : ∀ i, Fin (u i).tail.rows.length)
    (hj : Num Γ (fun i => (j i).val)) :
    Num Γ (fun i => ((u i).slot (.inr ((u i).tail.rows.get (j i)))).val) := by
  apply (h.front.add hj).congr
  intro i
  rw [right,Roster.rank_at]

theorem Read.labelSlot (j : ∀ i, Fin (u i).sites.rows.length)
    (hj : Num Γ (fun i => (j i).val)) :
    Num (Γ.bindFin fun i => ((u i).labels ((u i).sites.rows.get (j i))).rows.length)
      (fun z => ((u z.1).slot (.inl ⟨(u z.1).sites.rows.get (j z.1),
        ((u z.1).labels ((u z.1).sites.rows.get (j z.1))).rows.get z.2⟩)).val) := by
  have hj' : Num Γ (fun i => Roster.rank (u i).sites ((u i).sites.rows.get (j i))) :=
    hj.congr
    fun i => (Roster.rank_at _ _).symm
  have p := Roster.block_indices (fun i => (u i).sites) (fun i => (u i).labels)
    (fun i => (u i).front) (fun _ => rfl) h.count h.widths
    (fun i => (u i).sites.rows.get (j i)) hj'
  exact p.2.congr fun z => ((u z.1).left _ _).symm

end RegularOrder

end Node

end GI.LogSquared.FrameRAM
end
