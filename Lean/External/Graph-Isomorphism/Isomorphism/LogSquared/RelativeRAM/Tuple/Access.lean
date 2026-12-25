module

public import Isomorphism.LogSquared.RelativeRAM.Tuple.Select

@[expose] public section

/-! # Closing the wide, large-order case of the installed catalogue -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4500
set_option maxHeartbeats 820000
namespace GI.LogSquared.Wide.Wire.RelativeTuplePlay
open GI.LogSquared.Wide.Wire.TuplePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open GI.LogSquared.Models

variable {α : Type} {Γ : Formula.Context α}

open ModelPlay Star.Residual GI.RAM.Quartic
variable {q : α → Quest} {xs : ∀ i, List (q i).X} {g : ∀ i, (q i).d.G}

open MatchPlay RelativePowerPlay RelativeCosetPlay
variable {t : α → Tag} {z : ∀ i, Models.Answer (target (t i)).rows.length}

abbrev certificate (v : Tag) :=
  Chosen v.localGroup (action v) v.S.point v.S.refinement 40008

theorem access (s : Site Γ t) (h : ∀ i, certificate (t i)) :
    RelativeClassPlay.Access Γ t := by
  choose y hy r using h
  have w : Winner Γ t y := ⟨s,hy,fun i => r i _ (embed (t i)) (RelativeClassPlay.inject (t i))⟩
  exact w.access

theorem certificate_of_native {v : Diagram} (h : Native v) (j : Fin v.k)
    (a : (v.F.tags v.ρ j.val).Index) (wide : ¬ Short (v.tag j a))
    (big : (v.tag j a).E < Nat.card (v.tag j a).part) : certificate (v.tag j a) :=
  h.fits j a (Nat.lt_of_not_ge wide) big

theorem residual {v : α → Diagram} (s : Static Γ v) (h : ∀ i, Native (v i)) :
    RelativeClassPlay.Residual Γ v := by
  intro β Δ e inc j _ a _ t _ screen wide big
  have zero (i : β) : (t i).S.point.val = 0 :=
    (regular (s.installed (e i)) (j i) (a i)).zero
  have q : Site Δ t :=
    ⟨screen,s.width.weaken inc,(Num.const Δ 0).congr fun i => (zero i).symm⟩
  exact access q (fun i => certificate_of_native (h (e i)) (j i) (a i) (wide i) (big i))

end GI.LogSquared.Wide.Wire.RelativeTuplePlay
end
