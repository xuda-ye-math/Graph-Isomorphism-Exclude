module

public import Isomorphism.LogSquared.InnerRAM.Decision

@[expose] public section

/-! # Executing the inner-action test on a simple quotient -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 4500

namespace GI.LogSquared.InnerRAM

open GI.LogSquared.QuotientChief GI.RAM.First.Atom GI.Tables
open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.First.Labels
open GI.Faithful GI.Vector.Affine GI.FiniteAlgebra GI.Service
open GI.RAM.First.Quartic.Inflation
open GI.Vector.Affine.Frame.Chief GI.RAM.Quartic
open scoped _root_.Classical



theorem sameTable {m : ℕ} (c : Cover (Fin m)) (x : c.group) :
    (Codec.permutation (v c).n).put ((v c).act x) =
      (Codec.permutation m).put (c.group.subtype x) := by
  exact congrArg (fun f : c.group →* Perm m => (Codec.permutation m).put (f x))
    (Morphism.action c)

variable {α : Type} {Γ : Context α} {n : α → ℕ} {u : ∀ i, Cover (Fin (n i))}
    [∀ i, IsSimpleGroup (u i).denote] (F : ∀ i, Morphism (u i) (u i))
    (h : Morphism.Data F Γ)
include h

theorem ready : Ready Γ (fun i => model (F i)) := by
  refine ⟨(chart h.source).1,(chart h.source).2,?_⟩
  intro β Δ e inc r hr
  let z := fun i => u (e i)
  let f := fun i => F (e i)
  have hp : Morphism.Data f Δ :=
    ⟨QuotientChief.lift h.source inc,QuotientChief.lift h.target inc,
      Word.weaken h.images inc⟩
  let a := fun i => pull (z i) (r i)
  have up : Scan.Table Δ (fun i => (z i).group.subtype (a i)) := by
    apply Word.congr (up_table hp.source (fun i => r i) hr)
    exact fun i => sameTable (z i) (a i)
  have image := Morphism.evaluate f hp a up
  apply down_table hp.source (fun i => (f i).forward (a i))
  apply Word.congr image
  exact fun i => (sameTable (z i) ((f i).forward (a i))).symm

theorem accepted : Num Γ (fun i => bit (inner (F i))) := by
  apply (bit_not (bit_isZero (ready F h).saved.count)).congr
  intro i
  dsimp only [inner]
  cases (model (F i)).found <;> simp

theorem output :
    Scan.Table Γ (fun i => (u i).group.subtype (representative (F i))) := by
  apply Word.congr (up_table h.source (fun i => (model (F i)).result) (ready F h).result)
  exact fun i => sameTable (u i) (representative (F i))

end GI.LogSquared.InnerRAM
end
