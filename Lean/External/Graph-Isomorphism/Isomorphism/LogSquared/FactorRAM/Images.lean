module

public import Isomorphism.LogSquared.FactorRAM.Success

@[expose] public section

/-! # The selected small chart on every original generator -/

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

open GI.Tables.Label.Decode
open GI.RAM.First.Atom.General.Paired (view)

variable {m : ℕ}

theorem target_act (a : Alt m) : (target m).act a = a.val := by
  change (Equiv.refl (Fin m)).permCongrHom
    ((RightAction.ofPerm (Alt m).subtype).toPerm a) = _
  rw [RightAction.toPerm_ofPerm]
  rfl

variable {v : α → Atom.View} {s : ∀ i, List (v i).G} [∀ i, Finite (v i).G]
    (h : ScanList Γ v s) (c : SmallAlt.Plan m) (hs : ∀ i, listGroup (s i) = ⊤)
    (e : ∀ i, (v i).G ≃* Alt m)
    (pick : ∀ i, c.search (v i).D (s i) (hs i) = some (e i))

include h pick

theorem ScanList.preimages :
    PermList Γ (fun i => [(v i).act ((e i).symm c.a),(v i).act ((e i).symm c.b)]) := by
  have ok := fun i => success c (v i) (s i) (hs i) (e i) (pick i)
  have l := h.expanded m (fun i => (ok i).1)
  let x := fun i => (e i).symm c.a
  have a := l.hit l.seven x (fun i => (ok i).2.1)
  have b := l.hit (l.three c x a) (fun i => (e i).symm c.b) (fun i => (ok i).2.2)
  exact ((PermList.empty _).cons b).cons a

theorem ScanList.images :
    PermList Γ (fun i => (s i).map (fun g => (e i g).val)) := by
  have r := GI.RAM.First.Quartic.Inflation.Affine.Height.Enumerate.recover
    (Γ := Γ) v (fun _ => target m) s (fun _ => [c.a,c.b]) (fun _ => c.top)
    (fun i => (e i).toMonoidHom) (fun i => (e i).symm) (fun i => (e i).apply_symm_apply)
    (fun _ => []) (fun i => by
      refine Eq.trans ?_ ((MonoidHom.ker_eq_bot_iff (e i).toMonoidHom).mpr (e i).injective).symm
      simp [listGroup])
    h.degree (Num.const Γ m) h.data (PermList.empty _) (Word.const Γ _)
    (h.preimages c hs e pick)
  apply Word.congr r
  intro i
  exact congrArg (Codec.permutation m).list.put
    (List.map_congr_left fun g _ => target_act (e i g))

end Small

end GI.LogSquared.Wide.Wire.FactorPlay
end
