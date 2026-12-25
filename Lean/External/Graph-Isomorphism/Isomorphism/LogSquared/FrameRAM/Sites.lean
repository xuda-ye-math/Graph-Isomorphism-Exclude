module

public import Isomorphism.LogSquared.FrameRAM.Terminal
public import GIMachine.First.Quartic.LabelScheme.Roster

@[expose] public section

/-! # Test the active kernel one named position at a time -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

namespace Node
attribute [local instance] restrict tower
variable {a : α → Node}

open GI.RAM.First.Quartic.LabelScheme

abbrev quiet (v : Node) (g : v.H) (j : v.v.P.I) := label v.v.q.incl j g = 1

theorem quiet_iff (v : Node) (g : v.H) (l : List v.v.P.I)
    (full : ∀ j, j ∈ l) :
    (∀ j : Fin l.length, v.quiet g (l.get j)) ↔ g ∈ v.residual := by
  rw [residual,terminalGroup,MonoidHom.mem_ker]
  constructor
  · intro h
    funext j
    obtain ⟨k,rfl⟩ := List.mem_iff_get.mp (full j)
    exact h k
  exact fun e j => congrFun e _

structure Sites (Γ : Formula.Context α) (a : α → Node)
    (l : ∀ i, List (a i).v.P.I) : Prop where
  full : ∀ i j, j ∈ l i
  count : Num Γ (fun i => (l i).length)
  idle : ∀ {β : Type} {Δ : Formula.Context β} {e : β → α}, Inclusion Γ Δ e →
    ∀ (g : ∀ i, (a (e i)).H) (j : ∀ i, Fin (l (e i)).length),
      Scan.Table Δ (fun i => (a (e i)).act (g i)) → Num Δ (fun i => (j i).val) →
      Num Δ (fun i => bit ((a (e i)).quiet (g i) ((l (e i)).get (j i))))

variable {l : ∀ i, List (a i).v.P.I}

theorem Sites.test (s : Sites Γ a l) : Tests Γ a (fun i => (a i).residual) := by
  intro β Δ e k g hg
  let n := fun i => (l (e i)).length
  have c : Inclusion Γ (Δ.bindFin n) (e ∘ Sigma.fst) :=
    ⟨some ∘ k.port,fun j z => k.value j z.1⟩
  have w := s.idle c (fun z => g z.1) Sigma.snd (hg.liftFin n) (Num.finIndex Δ n)
  exact (bit_forall (q := fun i j => (a (e i)).quiet (g i) ((l (e i)).get j))
    (s.count.weaken k) w).congr fun i =>
      congrArg bit (propext ((a (e i)).quiet_iff (g i) _ (s.full (e i))))

end Node

end GI.LogSquared.FrameRAM
end
