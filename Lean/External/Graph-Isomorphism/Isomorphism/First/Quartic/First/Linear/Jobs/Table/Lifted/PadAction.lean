module

public import Isomorphism.First.Quartic.First.Linear.Jobs.Table.Lifted.PadParent

@[expose] public section

/-!
# Motion on the extended marking

The parent action is read from the original point action using the
first point over each parent. Duplicate that action on the new parents,
and repeat it on each inert column with its tag held fixed.
-/

noncomputable section

namespace GI.Quartic.TableRAM.Lifted.Cover.Pad

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.First.Affine.Single
open GI.Tables GI.Tables.Label GI.Tables.Label.Marking GI.Vector.Homogeneous.Terminal

variable {α : Type} {Γ : Context α} {G H : α → Type} [∀ i, Group (G i)] [∀ i, Group (H i)]
    {M : ∀ i, Marking (G i)} {g : ∀ i, G i} {v d n m : α → ℕ}

theorem combine (ρ : ∀ i, RightAction (G i) (Fin (n i)))
    (σ : ∀ i, RightAction (G i) (Fin (m i))) (g : ∀ i, G i)
    (hn : Num Γ n) (hm : Num Γ m)
    (hx : Scan.Table Γ (fun i => (ρ i).toPerm (g i)))
    (hy : Scan.Table Γ (fun i => (σ i).toPerm (g i))) :
    Scan.Table Γ (fun i => (Join.action (ρ i) (σ i)).toPerm (g i)) := by
  apply Scan.table (hn.add hm)
  exact joined hn hm hn
    (f := fun i x => ((ρ i).toPerm (g i) x).val)
    (g := fun i x => ((σ i).toPerm (g i) x).val)
    ((hx.liftFin n).apply (j := Sigma.snd) (Num.finIndex Γ n))
    ((hy.liftFin m).apply (j := Sigma.snd) (Num.finIndex Γ m))
    (fun i x => ((Join.action (ρ i) (σ i)).act x (g i)⁻¹).val)
    (fun _ _ => by rw [Join.act_left]; rfl) (fun _ _ => by rw [Join.act_right]; rfl)

theorem repeatAction (ρ : ∀ i, RightAction (G i) (Fin (n i))) (g : ∀ i, G i)
    (hn : Num Γ n) (hv : Num Γ v) (hp : Scan.Table Γ (fun i => (ρ i).toPerm (g i))) :
    Scan.Table Γ (fun i => (Columns.copies
      (fun _ : Fin (v i + 1) => MonoidHom.id (G i)) (ρ i)).toPerm (g i)) := by
  let l := fun i => (v i + 1) * n i
  obtain ⟨hj,hy⟩ := Affine.Chart.coordinates (Γ := Γ.bindFin l)
    (m := fun j => v j.1 + 1) (n := fun j => n j.1)
    Sigma.snd (hn.liftFin l) (Num.finIndex Γ l)
  have ht := (hp.liftFin l).apply (j := fun j => Columns.point j.2) hy
  exact Scan.table ((hv.add (Num.const _ 1)).mul hn) (Affine.Chart.tagged (hn.liftFin l)
    (fun j => Columns.column j.2) hj
    (fun j => (ρ j.1).toPerm (g j.1) (Columns.point j.2)) ht)

theorem motion (h : Marked Γ M g) (hv : Num Γ v) :
    Scan.Table Γ (fun i => (Padding.points (M i).points (M i).parents (v i)).toPerm (g i)) := by
  have hp : Scan.Table Γ (fun i => (M i).points.toPerm (g i)) := Scan.table h.n h.move
  have par := First.Quartic.Transitive.parent_perm (fun i => (M i).layer) h.n h.m
    (Word.vector h.n (f := fun i x => ((M i).layer.parent x).val) h.parent) g hp
  let σ := fun i => (M i).parents
  let μ := fun i => Padding.parents (σ i)
  have copies := repeatAction μ g (h.m.add h.m) hv (combine σ σ g h.m h.m par par)
  exact combine (fun i => (M i).points)
    (fun i => Columns.copies (fun _ : Fin (v i + 1) => MonoidHom.id (G i)) (μ i)) g
    h.n (extra h hv) hp copies

def pull {G H : Type} [Group G] [Group H] (f : H →* G) (A : Marking G) : Marking H :=
  ⟨A.n,A.m,A.points.comap f,A.parents.comap f,A.layer.comap f,A.active⟩

theorem moved (f : ∀ i, H i →* G i) (y : ∀ i, H i)
    (h : Marked Γ M (fun i => f i (y i))) :
    Marked Γ (fun i => pull (f i) (M i)) y := by
  refine ⟨h.n,h.m,h.parent,h.active,h.move.congr ?_⟩
  intro j
  change ((M j.1).points.act j.2 (f j.1 (y j.1))⁻¹).val =
    ((M j.1).points.act j.2 (f j.1 (y j.1)⁻¹)).val
  rw [map_inv]

end GI.Quartic.TableRAM.Lifted.Cover.Pad
