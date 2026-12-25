module

public import GIE.Affine.Images

@[expose] public section

/-! # Complete abelian marking from bounded input alone -/

noncomputable section
namespace GIE.Descent.Gap

open GI GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image
open GI.RAM.First.Quartic.LabelScheme GI.RAM.First.Labels
open GIE.Wire

variable {α : Type} {Γ : Context α} {n m : α → ℕ}
open GI.RAM.First.Quartic.Inflation GIE.Arrays GIE.Machine GI.FiniteAlgebra.Transport

variable {t : α → ℕ}
open GIE.Transport GIE.Columns Equiv GI.RAM.Quartic
variable {k : α → ℕ}
variable {b : α → ℕ} {G H : α → Type} [∀ i, Group (G i)] [∀ i, Group (H i)]
open GIE.Labels GIE.Closure
open GIE.Records (Weighted)
open GI.LogSquared GI.LogSquared.QuotientChief
variable {e : α → Gap}
open GI.Vector.Affine.Frame.Chief GIE.Directions
open scoped Classical Elementary IsMulCommutative
set_option maxHeartbeats 1250000
set_option maxRecDepth 4800
set_option exponentiation.threshold 4096
variable (h : ∀ i, (e i).comm) (w : Ready Γ e) (main : GI.CFSG)

include w in
theorem affine_shown :
    Shown (l := fun i => (e i).group) Γ
      (fun i => ((e i).affineCertificate (h i) main).mark) := by
  let d i := (e i).board (h i) main
  let n i := (d i).count
  have a := board_data h w main
  refine points_word (e := e) (a := fun i => (e i).imagePerm (h i) main) (m := n)
    (x := fun i => (d i).origin) a.size (affine_images h w main) a.count ?_
  exact ((Num.const _ 0).add ((a.data.prime.liftFin n).mul (Num.finIndex Γ n))).congr
    fun z => by
      change 0 + (d z.1).root.p*z.2.val = (0 : ZMod (d z.1).root.p).val + (d z.1).root.p*z.2.val
      rw [ZMod.val_zero]

theorem abelian_plan (classification : GI.CFSG) : Plan comm := by
  refine ⟨fun x => x.val.affineCertificate x.property classification,?_⟩
  intro α Γ a t
  exact (affine_shown (e := fun i => (a i).val) (fun i => (a i).property)
    (unpack t) classification).write

end GIE.Descent.Gap
