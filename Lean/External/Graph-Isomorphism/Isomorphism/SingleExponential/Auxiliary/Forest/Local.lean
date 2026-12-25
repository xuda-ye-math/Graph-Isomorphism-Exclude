module

public import Isomorphism.SingleExponential.Auxiliary.Forest.Transport
public import Isomorphism.SingleExponential.Auxiliary.Forest.Insert

@[expose] public section

/-!
# Executing a charged local split

The membership program can be replayed with any extra registers and
any argument from the input group. This is the exact test needed by
the Schreier packet builder for a proper subgroup.
-/

noncomputable section
namespace GI.RAM.Auxiliary.SingleExponential.Adaptive.ForestRAM

open Formula First First.Image First.Quartic.Inflation Affine.Mixed
open GI.Auxiliary.SingleExponential.Recursion GI.Auxiliary.SingleExponential
open First.Quartic.LabelScheme First.Affine.Chart.Letters TreeWire
open scoped Classical

variable {α : Type} {Γ : Context α} {q : α → Instance}
    {x : ∀ i, Frame Forest.history (q i)}

structure Physical (Γ : Context α) {q : α → Instance} (x : ∀ i, Frame Forest.history (q i))
    (b : ∀ i, Split (x i)) : Prop where
  forest : Word Γ (fun i => encode (q i) (b i).forest)
  mem : ∀ {β : Type} {Δ : Context β} (e : β → α) (k : Γ.Key → Δ.Key),
    (∀ a i, Δ.val (k a) i = Γ.val a (e i)) →
    ∀ g : ∀ i, (x (e i)).K, Scan.Table Δ (fun i => action (q (e i)) (g i).val) →
      Num Δ (fun i => bit ((g i).val ∈ (b (e i)).L))

namespace Input

variable (v : Input Γ x) (u : ∀ i, Finset (q i).X)
  (hu : Cover.Shown Γ (fun i => board (q i)) u)
include v hu

theorem bad : Num Γ (fun i => bit (Forest.Local.Bad (x i) (u i))) := by
  have c := Archive.Visible.count (children q _ u v.forest hu)
  have big := ForestRAM.le (Num.const _ 1024) (c.congr fun _ => TreeOrder.arity _ _ _)
  have alt := bit_and (v.even u hu) (v.containsAlt u hu)
  apply (bit_and (v.active u hu) (bit_not (bit_and big alt))).congr
  intro i
  rw [Forest.Local.Bad,← le_antisymm_iff]

omit hu in
theorem faults : Cover.Roster Γ (fun i => board (q i)) (fun i => Forest.Local.faults (x i)) := by
  let l := fun i => TreeOrder.nodes (q i) (Forest.tree (x i))
  let n := fun i => (l i).length
  have h := (v.liftFin n).bad (fun z => (l z.1).get z.2) (Archive.Visible.entries v.nodes)
  exact Archive.Visible.filter v.nodes (fun i p => decide (Forest.Local.Bad (x i) p))
    (h.congr fun _ => by simp only [decide_eq_true_eq,l])

theorem kept (g : ∀ i, (x i).K) (hg : Scan.Table Γ (fun i => action (q i) (g i).val)) :
    Num Γ (fun i => bit (Forest.Local.Kept (x i) (u i) (g i))) := by
  let l := fun i => TreeOrder.orbit (x i) (u i)
  let n := fun i => (l i).length
  let a := fun i (j : Fin (n i)) =>
    (⟨(l i).get j,by
      rw [Forest.Local.Orbit,← TreeOrder.orbit_set]
      exact List.mem_toFinset.mpr (List.get_mem _ _)⟩ : Forest.Local.Orbit (x i) (u i))
  have h := orbit q u hu x v.budget v.generators
  have c := Archive.Visible.count (children q _ u v.forest hu)
  have t := (v.liftFin n).code (fun z => u z.1) (hu.liftFin n) (fun z => a z.1 z.2)
    (Archive.Visible.entries h) (fun z => g z.1) (hg.liftFin n)
  have ev := (v.even u hu).liftFin n
  have p := bit_and (implies ev (Atoms.identity (c.liftFin n) t))
    (implies (bit_not ev) (Atoms.positive (c.liftFin n) t))
  let test := fun i (b : Forest.Local.Orbit (x i) (u i)) =>
    (Forest.Local.Even (x i) (u i) → Forest.Local.code (x i) (u i) (g i) b = 1) ∧
    (¬Forest.Local.Even (x i) (u i) → Equiv.Perm.sign (Forest.Local.code (x i) (u i) (g i) b) = 1)
  apply (bit_forall (q := fun i j => test i (a i j)) (Archive.Visible.count h) p).congr
  intro i
  apply congrArg bit
  apply propext
  have onto : Function.Surjective (a i) := fun b =>
    ⟨Forest.Local.index (x i) (u i) b,Subtype.ext (Forest.Local.get_index _ _ _)⟩
  exact (onto.forall (p := test i)).symm

theorem cut (hp : ∀ i, Forest.Local.Prim (x i)) (hb : ∀ i, Forest.Local.Bad (x i) (u i)) :
    Physical Γ x (fun i => Forest.Local.cut (x i) (u i) (hp i) (hb i)) := by
  refine ⟨v.forest,?_⟩
  intro β Δ e k he g hg
  apply ((v.pull e k he).kept (fun i => u (e i)) (hu.pull e k he) g hg).congr
  exact fun i => congrArg bit (propext (Forest.Local.mem_cut _ _ _ _ _).symm)

end Input
end GI.RAM.Auxiliary.SingleExponential.Adaptive.ForestRAM
