module

public import Isomorphism.LogSquared.FrameRAM.RegularPorts

@[expose] public section

/-! # Count local groups and test their coordinates using incidence of regular blocks -/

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
variable {v : Node} {m : v.Model}

namespace Ports
variable {a : α → Node} {p : ∀ i, (a i).Model} {d : ∀ i, Ports (p i)}
    {l : ∀ i, List (a i).v.P.I}

theorem order (d : Ports m) (j : v.v.P.I) :
    (∑ y, bit (d.owns j y)) = Nat.card (v.v.P.T j) := by
  let f : v.v.P.T j → {y // d.owns j y} := fun x => ⟨d.atSite ⟨j,x⟩,x,rfl⟩
  have hf : Function.Bijective f := by
    constructor
    · intro x y eq
      have e : (⟨j,x⟩ : Σ i, v.v.P.T i) = ⟨j,y⟩ :=
        d.atSite.injective (congrArg Subtype.val eq)
      simpa using e
    rintro ⟨y,x,rfl⟩
    exact ⟨x,rfl⟩
  rw [Nat.card_congr (Equiv.ofBijective f hf),Nat.card_eq_fintype_card,
    Fintype.card_subtype,Finset.card_filter]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases h : d.owns j x <;> simp [bit,h]

structure Read (Γ : Formula.Context α) {a : α → Node} {p : ∀ i, (a i).Model}
    (d : ∀ i, Ports (p i)) (l : ∀ i, List (a i).v.P.I) : Prop where
  degree : Num Γ (fun i => (a i).degree)
  count : Num Γ (fun i => (l i).length)
  full : ∀ i j, j ∈ l i
  distinct : ∀ i, (l i).Nodup
  see : ∀ {β : Type} {Δ : Formula.Context β} {e : β → α}, Inclusion Γ Δ e →
    ∀ (j : ∀ i, Fin (l (e i)).length) (y : ∀ i, Fin (a (e i)).degree),
      Num Δ (fun i => (j i).val) → Num Δ (fun i => (y i).val) →
      Num Δ (fun i => bit ((d (e i)).owns ((l (e i)).get (j i)) (y i)))

theorem Read.localSize (h : Read Γ d l)
    {β : Type} {Δ : Formula.Context β} {e : β → α} (inc : Inclusion Γ Δ e)
    (j : ∀ i, Fin (l (e i)).length) (hj : Num Δ (fun i => (j i).val)) :
    Num Δ (fun i => Nat.card ((a (e i)).v.P.T ((l (e i)).get (j i)))) := by
  let n := fun i => (a (e i)).degree
  have c : Inclusion Γ (Δ.bindFin n) (e ∘ Sigma.fst) :=
    ⟨some ∘ inc.port,fun k i => inc.value k i.1⟩
  have vis := h.see c (fun z => j z.1) Sigma.snd (hj.liftFin n) (Num.finIndex Δ n)
  exact ((h.degree.weaken inc).sumFin
    (f := fun i y => bit ((d (e i)).owns ((l (e i)).get (j i)) y)) vis).congr
    fun i => order _ _

end Ports
end Node

end GI.LogSquared.FrameRAM
end
