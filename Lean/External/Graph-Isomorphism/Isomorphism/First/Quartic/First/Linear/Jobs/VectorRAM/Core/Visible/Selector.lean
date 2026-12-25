module

public import Isomorphism.LogSquared.CoreRAM.Clock
public import GITheory.Bound.Enumeration.Scale
public import Isomorphism.First.Quartic.First.Linear.Jobs.VectorRAM.Core.Visible.Return
public import Isomorphism.First.Quartic.First.Linear.Jobs.VectorRAM.Radical.Locate
public import GIMachine.First.Atom.Grow.Outside
public import GIMachine.First.Atom.Route.Relay

@[expose] public section

/-!
# Seeing a minimal factor through the kernel generators
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.LogSquared.CoreRAM.Clock machineTime]

namespace GI.Quartic.Large.Linear.Jobs.VectorRAM.Core.Visible

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image
open GI.FiniteAlgebra.Transport GI.Tables GI.Service

open GI.Vector.Homogeneous.Split.Atoms GI.RadicalFree Subgroup

namespace Socle

structure Input {α : Type} (Γ : Context α) (p : α → Problem) : Prop where
  degree : Num Γ (fun i => (p i).v.n)
  param : Num Γ (fun i => (p i).d)
  scale : Num Γ (fun i => GI.LogSquared.CoreRAM.Clock.work (p i).d)
  five : ∀ i, 5 ≤ (p i).d
  roots : PermList Γ (fun i => (p i).s.map (p i).v.act)
  ker : PermList Γ (fun i => (p i).t.map (p i).v.act)

variable {α β : Type} {Γ : Context α} {p : α → Problem} {c : ∀ i, Cursor (p i)}

namespace Input

variable (h : Input Γ p) (hl : PermList Γ (fun i => (c i).l.map (p i).v.act))

include h

theorem pull {Δ : Context β} (e : β → α) (r : Γ.Key → Δ.Key)
    (he : ∀ k i, Δ.val (r k) i = Γ.val k (e i)) :
    Input Δ (fun i => p (e i)) :=
  ⟨h.degree.pull e r he,h.param.pull e r he,h.scale.pull e r he,fun i => h.five (e i),
    Word.pull h.roots e r he,Word.pull h.ker e r he⟩

theorem reindex (e : β → α) : Input (Γ.reindex e) (fun i => p (e i)) :=
  h.pull e id (fun _ _ => rfl)

include hl

theorem closed : Num Γ (fun i => bit (c i).closed) := by
  have hw := Atom.Grow.outside (fun i => (p i).v) (fun i => (c i).l)
    (fun i => (p i).t) h.degree hl h.ker
  apply (bit_isZero hw.count).congr
  intro i
  simp only [List.length_map,Option.length_toList_eq_zero_iff]

theorem chosen (a : ∀ i, ¬ (c i).closed) :
    Scan.Table Γ (fun i => (p i).v.act ((c i).seed (a i))) := by
  let K := fun i => listGroup (c i).l
  let v := fun i => (p i).v.restrict (K i)
  let s := fun i => fullList (K i) (c i).l rfl
  let φ := fun i => (p i).π.subgroupMap (K i)
  have hle : ∀ i, listGroup (p i).t ≤ K i := fun i => (p i).ker.le.trans (c i).contains
  let t := fun i => GI.Service.liftList (K i) (p i).t (hle i)
  let : ∀ i, Nontrivial ((K i).map (p i).π) := by
    intro i
    let q := (c i).outside.get (Option.ne_none_iff_isSome.mp (a i))
    have hq := (p i).v.D.outside_some (c i).l (p i).t
      (show (c i).outside = some q from (Option.some_get _).symm)
    exact ⟨⟨⟨_,mem_map_of_mem (p i).π hq.1⟩,1,fun he =>
      hq.2 ((p i).ker.ge (MonoidHom.mem_ker.mpr (congrArg Subtype.val he)))⟩⟩
  have ht : ∀ i, listGroup (t i) = (φ i).ker := by
    intro i
    dsimp only [t,φ]
    rw [liftList_eq,(p i).ker,Subgroup.ker_subgroupMap]
  have hs : PermList Γ (fun i => (s i).map (v i).act) := by
    apply Word.congr hl
    intro i
    exact congrArg (Codec.permutation (p i).v.n).list.put
      (Atom.Route.visible_full (p i).v (K i) (c i).l rfl).symm
  have hk : PermList Γ (fun i => (t i).map (v i).act) := by
    apply Word.congr h.ker
    intro i
    apply congrArg (Codec.permutation (p i).v.n).list.put
    exact ((List.map_map (l := t i) (g := (p i).v.act) (f := (K i).subtype)).symm.trans
      (congrArg (List.map (p i).v.act) (liftList_map (K i) (p i).t (hle i)))).symm
  exact Atom.General.atom Atom.General.select v s (fun _ => fullList_eq _ _ _)
    (T := fun i => ↥((K i).map (p i).π)) φ (fun _ => MonoidHom.subgroupMap_surjective _ _)
    t ht h.degree hs hk

end Input

end Socle

end GI.Quartic.Large.Linear.Jobs.VectorRAM.Core.Visible
