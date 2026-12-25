module

public import Isomorphism.First.Quartic.First.Linear.Jobs.Table.Lifted.Columns
public import GIMachine.First.Quartic.Radical.Parents
public import GIMachine.First.Direct.Mask.Majority

@[expose] public section

/-!
# Parent table and mask for padded markings

Count each original parent fiber before the extension. A copy in a
short fiber goes to the inactive twin of its parent. Only the points
in the original marking can have an active bit.
-/

noncomputable section

namespace GI.Quartic.TableRAM.Lifted.Cover.Pad

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.First.Affine.Single
open GI.Tables GI.Tables.Label GI.Tables.Label.Marking GI.Vector.Homogeneous.Terminal

variable {α : Type} {Γ : Context α} {G : α → Type} [∀ i, Group (G i)]
    {M : ∀ i, Marking (G i)} {g : ∀ i, G i} {v d : α → ℕ}

def extended {H : Type} [Group H] (A : Marking H) (d v : ℕ) : Marking H where
  n := A.n + Padding.extra v A.m
  m := A.m + A.m
  points := Padding.points A.points A.parents v
  parents := Padding.parents A.parents
  layer := Padding.layer A.layer d v
  active := Padding.active A.m v A.active

variable (h : Marked Γ M g)
include h

theorem sizes :
    Num (Γ.bindFin fun i => (M i).m) (fun j => ((M j.1).layer.children j.2).points.length) := by
  let n := fun i => (M i).n
  let m := fun i => (M i).m
  let k := fun j : Σ i, Fin (m i) => n j.1
  have w := Word.vector h.n (f := fun i x => ((M i).layer.parent x).val) h.parent
  have p := ((w.liftFin m).liftFin k).field ((Num.finIndex _ k).add (Num.const _ 1))
  have l := p.iteEq ((Num.finIndex Γ m).liftFin k) (Num.const _ 1) (Num.const _ 0)
  have e : Num ((Γ.bindFin m).bindFin k)
      (fun z => bit ((M z.1.1).layer.parent z.2 = z.1.2)) := by
    apply l.congr
    rintro ⟨⟨i,y⟩,x⟩
    rw [field_vector]
    simp only [Fin.val_inj]
    by_cases he : (M i).layer.parent x = y
    · rw [ite_eq_left he,bit_true he]
    rw [ite_eq_right he,bit_false he]
  apply (Direct.Mask.card (p := fun j x => (M j.1).layer.parent x = j.2)
    (h.n.liftFin m) e).congr
  intro j
  exact (Layer.fiber_length ..).symm

theorem route (hd : Num Γ d) :
    Num (Γ.bindFin fun i => (M i).m + (M i).m)
      (fun j => (Padding.route (M j.1).layer (d j.1) j.2).val) := by
  let m := fun i => (M i).m
  have i := Num.finIndex Γ m
  have p : Num (Γ.bindFin m)
      (fun j => (Padding.route (M j.1).layer (d j.1) (Join.left (m j.1) j.2)).val) := by
    apply ((sizes h).iteLe (hd.liftFin m) ((h.m.liftFin m).add i) i).congr
    intro j
    rw [Padding.route_left]
    split <;> rfl
  exact joined h.m h.m h.m
    (f := fun j x => (Padding.route (M j).layer (d j) (Join.left (m j) x)).val)
    (g := fun _ x => x.val) p i
    (fun j x => (Padding.route (M j).layer (d j) x).val)
    (fun _ _ => rfl) (fun _ _ => by rw [Padding.route_right]; rfl)

theorem extra (hv : Num Γ v) : Num Γ (fun i => Padding.extra (v i) (M i).m) :=
  (hv.add (Num.const _ 1)).mul (h.m.add h.m)

theorem parent (hd : Num Γ d) (hv : Num Γ v) :
    Num (Γ.bindFin fun i => (extended (M i) (d i) (v i)).n)
      (fun j => ((extended (M j.1) (d j.1) (v j.1)).layer.parent j.2).val) := by
  let m := fun i => (M i).m + (M i).m
  let l := fun i => Padding.extra (v i) (M i).m
  have w := Word.vector (h.m.add h.m)
    (f := fun i j => (Padding.route (M i).layer (d i) j).val) (route h hd)
  have hy := Affine.Chart.coordinates (Γ := Γ.bindFin l)
    (m := fun j => v j.1 + 1) (n := fun j => m j.1)
    Sigma.snd ((h.m.add h.m).liftFin l) (Num.finIndex Γ l)
  have y := ((w.liftFin l).field (hy.2.add (Num.const _ 1))).congr
    (fun j => field_vector _ (Columns.point j.2))
  refine joined h.n (extra h hv) (Num.const Γ 0)
    (f := fun i x => ((M i).layer.parent x).val)
    (g := fun i x => (Padding.route (M i).layer (d i) (Columns.point x)).val) h.parent y
    (fun i x => (Padding.parent (M i).layer (d i) (v i) x).val) ?_ ?_
  · intro i j
    rw [show Join.left (l i) j = Padding.original (m := (M i).m) (v i) j from rfl,
      Padding.parent_original]
    rfl
  intro i j
  rw [Nat.zero_add]
  simp only [Padding.parent,Join.right,finSumFinEquiv.symm_apply_apply]

theorem active (hv : Num Γ v) :
    Num (Γ.bindFin fun i => (M i).n + Padding.extra (v i) (M i).m)
      (fun j => bit (j.2 ∈ Padding.active (M j.1).m (v j.1) (M j.1).active)) := by
  refine joined h.n (extra h hv) (Num.const Γ 0)
    (f := fun i x => bit (x ∈ (M i).active)) (g := fun _ _ => 0) h.active (Num.const _ 0)
    (fun i x => bit (x ∈ Padding.active (M i).m (v i) (M i).active)) ?_ ?_
  · intro i j
    apply congrArg bit
    exact propext (Finset.mem_map' _)
  intro i j
  apply bit_false
  intro he
  obtain ⟨x,_,hx⟩ := Finset.mem_map.mp he
  exact Join.separate x j hx

end GI.Quartic.TableRAM.Lifted.Cover.Pad
