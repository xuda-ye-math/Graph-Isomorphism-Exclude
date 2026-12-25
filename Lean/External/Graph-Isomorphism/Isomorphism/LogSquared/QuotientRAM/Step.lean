module

public import Isomorphism.LogSquared.QuotientRAM.Series
public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Chief.Refine.Run
public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Chief.Step
public import GIMachine.First.Atom.Pointwise.Domain

@[expose] public section

/-! # One measured refinement without an abelian cardinality bound -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 4500

namespace GI.LogSquared.QuotientChief
open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.First.Labels
open GI.Faithful GI.Vector.Affine GI.FiniteAlgebra GI.Service
open GI.RAM.First.Quartic.Inflation
open GI.Vector.Affine.Frame.Chief GI.RAM.Quartic
open scoped _root_.Classical

variable {m : ℕ} (c : Cover (Fin m))

open GI.RAM.First.Quartic.Inflation.Affine

variable {α β : Type} {Γ : Context α} {Δ : Context β}
    {n : α → ℕ} {z : ∀ i, Cover (Fin (n i))}
    (h : Explicit.Wire.Given Γ z)

include h

theorem lift {e : β → α} (inc : Inclusion Γ Δ e) :
    Explicit.Wire.Given Δ (fun i => z (e i)) :=
  ⟨h.degree.weaken inc,Word.weaken h.gens inc,Word.weaken h.relations inc⟩

theorem base :
    PermList Γ (fun i => (bottom (z i)).gens.map (act (z i))) := by
  let w := fun i => Nonprincipal.searchView (view (z i))
  have hr : PermList Γ (fun i => (z i).relations.map (w i).act) := by
    apply Word.congr h.relations
    intro i
    simp only [w,Nonprincipal.search_act]
    rfl
  apply Word.congr (Atom.Pointwise.reduced w (fun i => (z i).relations) h.degree hr)
  intro i
  simp only [w,Nonprincipal.search_act]
  rfl

variable (B : ∀ i, Node (z i)) (hb : PermList Γ (fun i => (B i).gens.map (act (z i))))

include hb

theorem terminal : Num Γ (fun i => bit ((B i).group = ⊤)) := by
  have g : PermList Γ (fun i => (frame (z i)).gens.map (act (z i))) := h.gens
  apply (g.included hb h.degree).congr
  intro i
  rw [listGroup_map,listGroup_map,Subgroup.map_le_map_iff_of_injective (view (z i)).faithful,
    (frame (z i)).generated,(B i).generated,top_le_iff]

theorem proper (hp : ∀ i, (B i).group ≠ ⊤) :
    PermList Γ (fun i => (nextNode (B i) (hp i)).gens.map (act (z i))) := by
  let w := fun i => Nonprincipal.searchView (view (z i))
  have hg : PermList Γ (fun i => (frame (z i)).gens.map (w i).act) := by
    apply Word.congr h.gens
    intro i
    simp only [w,Nonprincipal.search_act]
    rfl
  have ht : Nonprincipal.Given Γ w B := by
    apply Word.congr hb
    intro i
    simp only [w,Nonprincipal.search_act]
  have hw := Nonprincipal.oneStep w (fun i => (frame (z i)).gens)
    (fun i => (frame (z i)).generated) B hp h.degree hg ht
  refine ChiefScan.refine (fun i => view (z i)) h.degree h.gens B (fun i =>
    (B i).oneStep (frame (z i)).domain (frame (z i)).gens (frame (z i)).generated (hp i)) hb ?_ ?_
  · apply Word.congr hw.1
    intro i
    simp only [w,Nonprincipal.search_act]
  apply Word.congr hw.2
  intro i
  simp only [w,Nonprincipal.search_act]

theorem step :
    PermList Γ (fun i => (advanceOne (z i) (B i)).gens.map (act (z i))) := by
  refine cases_word (terminal h B hb) ?_ ?_
  · apply Word.congr (Word.reindex hb Subtype.val)
    intro i
    simp only [advanceOne,dite_eq_left i.property,Function.comp_apply]
  let e := @Subtype.val α (fun i => ¬ (B i).group = ⊤)
  apply Word.congr (proper (h.pull e) (fun i => B (e i)) (Word.reindex hb e)
    (fun i => i.property))
  intro i
  simp only [advanceOne,dite_eq_right i.property,e]

end GI.LogSquared.QuotientChief
end
