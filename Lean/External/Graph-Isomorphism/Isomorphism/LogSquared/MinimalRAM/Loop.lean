module

public import Isomorphism.LogSquared.MinimalRAM.LowerWord
public import Isomorphism.LogSquared.MinimalRAM.Walk

@[expose] public section

/-! # The descent loop and its uniform state bound -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 4500

namespace GI.LogSquared.MinimalRAM

open GI.LogSquared.QuotientChief GI.RAM.First.Atom GI.Tables GI.ChiefStep
open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.First.Labels
open GI.Faithful GI.Vector.Affine GI.FiniteAlgebra GI.Service
open GI.RAM.First.Quartic.Inflation
open GI.Vector.Affine.Frame.Chief GI.RAM.Quartic
open scoped _root_.Classical



variable {α : Type} {Γ : Context α} {n : α → ℕ} {z : ∀ i, Cover (Fin (n i))}

theorem trial_word (h : Explicit.Wire.Given Γ z) (j : ∀ i, Index (z i))
    (hj : Num Γ (fun i => (j i).val)) :
    PermList Γ (fun i => (trial (z i) (j i)).map (z i).group.subtype) := by
  let k := fun i => (j i).val
  let v := fun i r => (Codec.permutation (n i)).list.put
    ((walk (z i) (j i) r).map (z i).group.subtype)
  let Δ := (Γ.bindFin k).adjoin (fun a => v a.1 a.2.val)
  have e : Inclusion Γ Δ Sigma.fst := ⟨some ∘ some,fun _ _ => rfl⟩
  have nstep : Num Δ (fun a => a.2.val) := (Num.finIndex Γ k).pull id some (fun _ _ => rfl)
  have old : PermList Δ (fun a => (walk (z a.1) (j a.1) a.2.val).map (z a.1).group.subtype) :=
    Word.input Δ none
  have idx := (hj.weaken e).sub (nstep.add (Num.const Δ 1))
  have move : Word Δ (fun a => v a.1 (a.2.val+1)) :=
    lower_word (QuotientChief.lift h e) (fun a => back (z a.1) (j a.1) a.2.val) idx _ old
  have init : Word Γ (fun i => v i 0) := listed h _ (hj.add (Num.const Γ 1))
  have cap := (h.degree.mul h.degree).congr (fun i => (pow_two (n i)).symm)
  apply Word.iterateFin (v := v) init hj move (Atom.Probe.space_num h.degree cap)
  intro i r _
  apply Atom.Probe.list_size
  rw [List.length_map]
  exact size _ _ _

end GI.LogSquared.MinimalRAM
end
