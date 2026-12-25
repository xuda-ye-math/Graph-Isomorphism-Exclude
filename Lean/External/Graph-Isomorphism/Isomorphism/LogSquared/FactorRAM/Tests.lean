module

public import Isomorphism.LogSquared.FactorRAM.Enumerate

@[expose] public section

/-! # Constant-order and prime-power tests on faithful actions -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.FactorPlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.First.Quartic.Inflation
open GI.RAM.Quartic GI.RAM.Quartic.Focus GI.Faithful GI.Faithful.Ordinary
open GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.LogSquared.Feedback GI.LogSquared.Wide.Focused

open GI.Tables GI.Tables.Fixed GI.Faithful.Ordinary.Table.Local
open GI.Vector.Homogeneous.Terminal

open GI.LogSquared.Wide.Wire.TablesRun GI.ChiefStep Factors.FirstLayer
open GI.RAM.Quartic.Aligned.Common
open GI.Graph.FirstPlans.Frame.Layers (packet columns)
open GI.Quartic.OrdinaryRAM (Call)

variable {α : Type} {Γ : Formula.Context α}

open GI.LogSquared.Wide.Wire.Cascade (allowance capacity)

open GI.Abelian.Realize

open GI.Quartic.Large.Linear.Engine.Order (binary_order)
open GI.RAM.First.Quartic.Inflation.Affine.Principal (equal_num)

namespace Small

variable (v : α → Atom.View) (hn : Num Γ (fun i => (v i).n))

include hn

theorem order_eq (s : ∀ i, List (v i).G)
    (hs : PermList Γ (fun i => (s i).map (v i).act)) (k : ℕ) :
    Num Γ (fun i => bit ((v i).D.order (s i) = k)) :=
  (equal_num (binary_order v s hn hs) (Word.const _ (Binary.code k))).congr
    (fun _ => congrArg bit (propext Binary.injective.eq_iff))

theorem torsion (x : ∀ i, (v i).G)
    (hx : Scan.Table Γ (fun i => (v i).act (x i))) (k : ℕ) :
    Num Γ (fun i => bit ((x i)^k = 1 ∧ x i ≠ 1)) := by
  have test (y : ∀ i, (v i).G) (hy : Scan.Table Γ (fun i => (v i).act (y i))) :
      Num Γ (fun i => bit (y i = 1)) := by
    apply (bit_isZero (hy.distance_num (Scan.Table.identity hn) hn)).congr
    intro i
    rw [Scan.distance_eq,← map_one (v i).act,(v i).faithful.eq_iff]
  exact bit_and (test (fun i => (x i)^k)
    (Word.congr (hx.power hn (Num.const _ k)) (fun i => congrArg (Codec.permutation (v i).n).put (map_pow (v i).act (x i) k).symm)))
    (bit_not (test x hx))

end Small

end GI.LogSquared.Wide.Wire.FactorPlay
end
