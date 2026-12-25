module

public import Isomorphism.LogSquared.RelativeRAM.Tuple.Certified

@[expose] public section

/-! # The program reads the winner before selecting a classical alphabet -/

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

abbrev atFamily (s : Tag) (j : Trial (target s).rows.length) (v : MatchPlay.Family j) :=
  Report (target s) (action s) s.S.point s.S.refinement 40008
    (Format.ofTrial j) j.val.m (j.val.p^(j.val.a/2)) v

structure Winner (Γ : Formula.Context α) (t : α → Tag)
    (z : ∀ i, Models.Answer (target (t i)).rows.length) : Prop where
  site : Site Γ t
  result : ∀ i, Models.scan (target (t i)).rows = some (z i)
  report : ∀ i, atFamily (t i) (z i).1 (z i).2

namespace Winner
variable (w : Winner Γ t z)
include w

theorem pull {β : Type} {Δ : Formula.Context β} {e : β → α} (inc : Inclusion Γ Δ e) :
    Winner Δ (fun i => t (e i)) (fun i => z (e i)) :=
  ⟨⟨screen_pull w.site.screen inc,w.site.width.weaken inc,w.site.point.weaken inc⟩,
    fun i => w.result (e i),fun i => w.report (e i)⟩

theorem given : Given Γ (fun i => (z i).1.val) :=
  parse (chosen_parameter (target_ready w.site) w.result)

theorem tag : Word Γ (fun i => (Format.ofTrial (z i).1).marker (z i).2) :=
  chosen_family (target_ready w.site) w.result

theorem space : Space Γ (fun i => Format.ofTrial (z i).1) (fun i => (z i).1.val.m) :=
  ModelPlay.space (target_ready w.site).rows.count (fun i => (z i).1) w.given

theorem change (v : ∀ i, MatchPlay.Family (z i).1) (h : ∀ i, (z i).2 = v i) :
    ∀ i, atFamily (t i) (z i).1 (v i) := fun i => (h i) ▸ w.report i

end Winner

end GI.LogSquared.Wide.Wire.RelativeTuplePlay
end
