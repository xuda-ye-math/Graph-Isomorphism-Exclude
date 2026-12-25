module

public import Isomorphism.First.Quartic.First.Linear.Jobs.VectorRAM.Radical.Advance

@[expose] public section

/-!
# Computing the preimage of a solvable radical on a faithful cover
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.LogSquared.CoreRAM.Clock machineTime]

namespace GI.Quartic.Large.Linear.Jobs.VectorRAM.Radical

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image
open GI.Service GI.Vector.Homogeneous.Split GI.Vector.Homogeneous.Terminal

open GI.RAM.First.Quartic.Inflation.Affine

namespace Input

variable {α β : Type} {Γ : Context α} {p : α → Problem} {z : ∀ i, (p i).Frame}

variable (h : Input Γ p)

include h

theorem result : Nonprincipal.Given Γ (fun i => (p i).v) (fun i => (p i).result.node) := by
  let state := fun i m => ((p i).next)^[m] (p i).initial
  let w := fun i m => (p i).tape (state i m)
  let Δ := (Γ.reindex (@Prod.fst α ℕ)).adjoin (fun z => w z.1 z.2)
  have f : Input Δ (fun z => p z.1) := h.pull Prod.fst some (fun _ _ => rfl)
  have old : Known Δ (p := fun z => p z.1) (fun z => state z.1 z.2) :=
    Known.read (Word.input Δ none)
  have step : Word Δ (fun z => w z.1 (z.2 + 1)) := by
    apply (f.step old).congr
    intro z
    simp only [w,state,Function.iterate_succ_apply']
  have run := Word.iterate (v := w) h.initial h.count step h.bound
    (fun i j _ => (p i).tape_size (state i j))
  have final := Known.read (p := p) (z := fun i => state i (p i).count) run
  apply Word.congr final.base
  intro i
  exact congrArg (p i).encode (p i).result_eq.symm

end Input

theorem computes : Computes := by
  intro α Γ v L inst π hπ d hg s hs test ht degree param scale large roots visible
  let p := fun i => Problem.mk (v i) (L i) (π i) (hπ i) (d i) (hg i) (s i)
    (hs i) (test i) (ht i)
  have h : Input Γ p := ⟨degree,param,scale,large,roots,visible⟩
  exact h.result

end GI.Quartic.Large.Linear.Jobs.VectorRAM.Radical
