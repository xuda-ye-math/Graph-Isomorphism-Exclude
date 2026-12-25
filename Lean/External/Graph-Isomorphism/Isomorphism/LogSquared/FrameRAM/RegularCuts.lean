module

public import Isomorphism.LogSquared.FrameRAM.RegularSites

@[expose] public section

/-! # Compute every clipped permutation directly from the incidence relation -/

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

theorem Read.markedAt (h : Read Γ d l) {β : Type} {Δ : Formula.Context β} {e : β → α}
    (inc : Inclusion Γ Δ e) {B : ∀ i, Finset (a (e i)).v.P.I}
    (mask : Mask Δ (a ∘ e) (fun i => l (e i)) B)
    (y : ∀ i, Fin (a (e i)).degree) (hy : Num Δ (fun i => (y i).val)) :
    Num Δ (fun i => bit ((d (e i)).marked (B i) (y i))) := by
  let n := fun i => (l (e i)).length
  have c : Inclusion Γ (Δ.bindFin n) (e ∘ Sigma.fst) :=
    ⟨some ∘ inc.port,fun k i => inc.value k i.1⟩
  have c' : Inclusion Δ (Δ.bindFin n) Sigma.fst := ⟨some,fun _ _ => rfl⟩
  have vis := h.see c Sigma.snd (fun z => y z.1) (Num.finIndex Δ n) (hy.liftFin n)
  have mem := mask c' Sigma.snd (Num.finIndex Δ n)
  apply (bit_exists (q := fun i j => (l (e i)).get j ∈ B i ∧
    (d (e i)).owns ((l (e i)).get j) (y i)) (h.count.weaken inc) (bit_and mem vis)).congr
  intro i
  apply congrArg bit
  apply propext
  constructor
  · rintro ⟨j,hj,hx⟩
    exact ⟨_,hj,hx⟩
  rintro ⟨j,hj,hx⟩
  obtain ⟨k,rfl⟩ := List.mem_iff_get.mp (h.full (e i) j)
  exact ⟨k,hj,hx⟩

theorem Read.cuts (h : Read Γ d l) : Model.Cuts Γ (a := a) p l := by
  intro β Δ e inc B mask g hg
  let n := fun i => (a (e i)).degree
  have c : Inclusion Γ (Δ.bindFin n) (e ∘ Sigma.fst) :=
    ⟨some ∘ inc.port,fun k i => inc.value k i.1⟩
  have hm : Mask (Δ.bindFin n) (a ∘ (e ∘ Sigma.fst)) (fun z => l (e z.1))
      (fun z => B z.1) := by
    intro γ Ω u x
    exact mask (e := Sigma.fst ∘ u) ⟨x.port ∘ some,fun k i => x.value (some k) i⟩
  have j := Num.finIndex Δ n
  have active := h.markedAt (B := fun z => B z.1) c (@hm) Sigma.snd j
  have old := (hg.liftFin n).apply (j := Sigma.snd) j
  apply Scan.table (h.degree.weaken inc)
  apply (Num.iteEq active (Num.const _ 1) j old).congr
  intro z
  simp only [(d (e z.1)).clip,bit_eq,apply_ite Fin.val,Function.comp_apply]

end Ports
end Node

end GI.LogSquared.FrameRAM
end
