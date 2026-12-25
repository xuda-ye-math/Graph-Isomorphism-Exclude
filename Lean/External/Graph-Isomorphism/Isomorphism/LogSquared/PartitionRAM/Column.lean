module

public import Isomorphism.LogSquared.PartitionRAM.Kernel
public import Isomorphism.First.Quartic.Ordinary.LayerFrame.Register

@[expose] public section

/-! # Restrict each canonical generator to one cell in the terminal partition -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.PartitionRAM
open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image
open GI.RAM.FrameTable GI.Faithful GI.Faithful.Ordinary GI.Bound
open GI.LogSquared.Wide

open GI.Quartic.OrdinaryRAM.Regular.Layers.Visible
open GI.Service

section
variable {a : ℕ} {j : Faithful.Input a} (t : Terminal j cutMonomial)
def lifted := fullList t.K t.gens t.generated

theorem lifted_eq : Promotion.kernel t = (lifted t).map (fun g => g.val.val) := by
  unfold Promotion.kernel lifted fullList
  exact (congrArg (List.map j.cover.group.subtype)
    (liftList_map t.K t.gens t.generated.le)).symm.trans (List.map_map ..)
end

variable {α : Type} {Γ : Formula.Context α} {d : α → ℕ} {x : ∀ i, Faithful.Input (d i)}

variable {t : ∀ i, Terminal (x i) cutMonomial}
theorem column (hn : Num Γ (fun i => (x i).degree))
    (hk : Word Γ (fun i => Promotion.key (t i).cell))
    (hr : PermList Γ (fun i => Promotion.kernel (t i)))
    (a : ∀ i, Fin (t i).m) (ha : Num Γ (fun i => (a i).val)) :
    PermList Γ (fun i => ((t i).singleGens (a i)).map (t i).extended.subtype) := by
  let l := fun i => lifted (t i)
  let k := fun i => (l i).length
  have hl : PermList Γ (fun i => (l i).map fun g => g.val.val) :=
    Word.congr hr fun i => congrArg (Codec.permutation _).list.put (lifted_eq (t i))
  have h := Atom.Probe.entries (l := l) (f := fun _ g => g.val.val) hl hn
  have tab := clip (Γ := Γ.bindFin k) (n := fun z => (x z.1).degree)
    (m := fun z => (t z.1).m) (o := fun z => (t z.1).cell)
    (hk.liftFin k) (fun z => a z.1)
    (fun z => Promotion.pointwise (t z.1) (a z.1) ((l z.1).get z.2))
    (hn.liftFin k) (ha.liftFin k) h
  unfold PermList
  apply Word.congr (Atom.Probe.mapTables (l := l) (fun i g => ((t i).single (a i) g).val)
    (hl.count.congr fun _ => List.length_map _) tab)
  intro i
  simp only [Terminal.singleGens,List.map_map]
  rfl

end GI.LogSquared.PartitionRAM
end
