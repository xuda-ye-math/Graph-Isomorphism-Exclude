module

public import Isomorphism.LogSquared.FrameRAM.RegularList

@[expose] public section

/-! # Compute local identity tests and the exact logarithmic label weights -/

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

theorem Read.sites (h : Read Γ d l) : Sites Γ a l := by
  refine ⟨h.full,h.count,?_⟩
  intro β Δ e inc g j hg hj
  let n := fun i => (a (e i)).degree
  have c : Inclusion Γ (Δ.bindFin n) (e ∘ Sigma.fst) :=
    ⟨some ∘ inc.port,fun k i => inc.value k i.1⟩
  have index := Num.finIndex Δ n
  have vis := h.see c (fun z => j z.1) Sigma.snd (hj.liftFin n) index
  have fixed := bit_eq_num ((hg.liftFin n).apply (j := Sigma.snd) index) index
  apply (bit_forall (q := fun i y =>
    ¬ ((d (e i)).owns ((l (e i)).get (j i)) y ∧
    ¬ ((a (e i)).act (g i) y).val = y.val)) (h.degree.weaken inc)
    (bit_not (bit_and vis (bit_not fixed)))).congr
  intro i
  rw [(d (e i)).fixed]
  simp only [Fin.val_inj,not_and,not_not]

theorem Read.weights (h : Read Γ d l)
    (size : ∀ i j, (a i).v.P.u j = Nat.clog 2 (Nat.card ((a i).v.P.T j))) :
    Weights Γ a l := by
  let n := fun i => (l i).length
  have inc : Inclusion Γ (Γ.bindFin n) Sigma.fst := ⟨some,fun _ _ => rfl⟩
  exact ⟨h.sites,h.distinct,(Cap.log_num (h.localSize inc Sigma.snd (Num.finIndex Γ n))).congr
    fun z => (size z.1 _).symm⟩

end Ports
end Node

end GI.LogSquared.FrameRAM
end
