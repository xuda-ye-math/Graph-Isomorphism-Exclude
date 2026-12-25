module

public import GIMachine.First.Affine.Chart.Seed.Stages
public import GIMachine.First.Quartic.LabelScheme.Roster
public import GIMachine.Quartic.Affine.Advance.Sum

@[expose] public section

/-!
# A simultaneous orbit on two numbered sets

Keep synchronization by joining each pair of generator tables. The orbit
search has at most the product of the two set sizes many states, regardless
of the size of the group or the kernel of either action.
-/

noncomputable section

namespace GI.RAM.Auxiliary.SingleExponential.PairOrbit

open Formula First First.Image First.Quartic.Inflation Affine.Principal
open First.Affine.Chart First.Quartic.LabelScheme GI.Vector.Affine Equiv GI.Sift

abbrev motion {G : Type} [Group G] {n m : ℕ}
    (f : G →* Perm (Fin n)) (g : G →* Perm (Fin m)) :=
  (RightAction.ofPerm f).prod (RightAction.ofPerm g)

private theorem exact_orbit {G : Type} [Group G] {n m : ℕ}
    (f : G →* Perm (Fin n)) (g : G →* Perm (Fin m)) (s : List G) (hs : listGroup s = ⊤)
    (x y : Fin n) (u v : Fin m) :
    (∃ r ∈ orbitReps (motion f g) (x,u) s, (motion f g).act (x,u) r = (y,v)) ↔
      ∃ r, f r x = y ∧ g r u = v := by
  constructor
  · rintro ⟨r,_,hr⟩
    exact ⟨r⁻¹,by rw [map_inv]; exact congrArg Prod.fst hr,
      by rw [map_inv]; exact congrArg Prod.snd hr⟩
  rintro ⟨r,hx,hu⟩
  obtain ⟨w,hw,e⟩ := orbitReps_complete (motion f g) (x,u) s
    (g := r⁻¹) (hs.symm ▸ Subgroup.mem_top _)
  exact ⟨w,hw,e.trans (by simp [motion,hx,hu])⟩

variable {α : Type} {Γ : Context α} {G : α → Type} [∀ i, Group (G i)] {n m : α → ℕ}
    (f : ∀ i, G i →* Perm (Fin (n i))) (g : ∀ i, G i →* Perm (Fin (m i)))
    (hn : Num Γ n) (hm : Num Γ m) (x : ∀ i, Fin (n i)) (u : ∀ i, Fin (m i))
    (hx : Num Γ (fun i => (x i).val)) (hu : Num Γ (fun i => (u i).val))

include hn hm hx hu

theorem coordinates (r : ∀ i, G i)
    (hr : Scan.Table Γ (fun i => Frame.direct (f i) (g i) (r i))) :
    Num Γ (fun i => ((motion (f i) (g i)).act (x i,u i) (r i)).1.val) ∧
      Num Γ (fun i => ((motion (f i) (g i)).act (x i,u i) (r i)).2.val) := by
  have t : Scan.Table Γ (fun i => Frame.direct (f i) (g i) (r i)⁻¹) :=
    Word.congr (hr.inv (hn.add hm)) (fun i => by simp only [map_inv])
  constructor
  · apply (t.apply (j := fun i => Fin.castAdd (m i) (x i)) hx).congr
    intro i
    change (SumRows.disjoint (f i (r i)⁻¹) (g i (r i)⁻¹) _).val = ((f i (r i))⁻¹ (x i)).val
    rw [SumRows.left, map_inv]
    rfl
  apply ((t.apply (j := fun i => Fin.natAdd (n i) (u i)) (hn.add hu)).sub hn).congr
  intro i
  change (SumRows.disjoint (f i (r i)⁻¹) (g i (r i)⁻¹) _).val - n i =
    ((g i (r i))⁻¹ (u i)).val
  rw [SumRows.right, map_inv (g i), Fin.val_natAdd, Nat.add_sub_cancel_left]

theorem compare : Seed.Matches Γ (fun i => motion (f i) (g i)) (fun i => (x i,u i))
    (fun i => Frame.direct (f i) (g i)) := by
  intro β Δ e k he a b ha hb
  have c := coordinates (Γ := Δ) (fun i => f (e i)) (fun i => g (e i))
    (hn.pull e k he) (hm.pull e k he) (fun i => x (e i)) (fun i => u (e i))
    (hx.pull e k he) (hu.pull e k he)
  have s := c a ha
  have t := c b hb
  apply (bit_and (bit_eq_num s.1 t.1) (bit_eq_num s.2 t.2)).congr
  intro i
  rw [Fin.val_inj,Fin.val_inj,Prod.ext_iff]

variable (l : ∀ i, List (G i)) (hf : PermList Γ (fun i => (l i).map (f i)))
    (hg : PermList Γ (fun i => (l i).map (g i)))
include hf hg

theorem representatives : PermList Γ (fun i =>
    (orbitReps (motion (f i) (g i)) (x i,u i) (l i)).map (Frame.direct (f i) (g i))) :=
  Seed.stages (fun i => motion (f i) (g i)) (fun i => (x i,u i))
    (fun i => Frame.direct (f i) (g i)) l (hn.add hm)
    ((hn.mul hm).congr fun _ => by rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin])
    (SumRows.direct l f g hn hm hf hg) (fun _ => orbitReps_length _ _ _)
    (compare f g hn hm x u hx hu)

theorem test (hl : ∀ i, listGroup (l i) = ⊤)
    (y : ∀ i, Fin (n i)) (v : ∀ i, Fin (m i))
    (hy : Num Γ (fun i => (y i).val)) (hv : Num Γ (fun i => (v i).val)) :
    Num Γ (fun i => bit (∃ r, f i r (x i) = y i ∧ g i r (u i) = v i)) := by
  let s := fun i => orbitReps (motion (f i) (g i)) (x i,u i) (l i)
  let k := fun i => (s i).length
  let p := fun i => Frame.direct (f i) (g i)
  have h := representatives f g hn hm x u hx hu l hf hg
  have t := Atom.Probe.entries (l := s) (f := fun i => p i) h (hn.add hm)
  have e := coordinates (Γ := Γ.bindFin k) (fun z => f z.1) (fun z => g z.1)
    (hn.liftFin k) (hm.liftFin k) (fun z => x z.1) (fun z => u z.1)
    (hx.liftFin k) (hu.liftFin k) (fun z => (s z.1).get z.2) t
  have a := bit_and (bit_eq_num e.1 (hy.liftFin k)) (bit_eq_num e.2 (hv.liftFin k))
  have b := Atom.Probe.count (l := s) (f := fun i => p i) h
  apply (bit_exists (q := fun i j =>
    (motion (f i) (g i)).act (x i,u i) ((s i).get j) = (y i,v i)) b
      (a.congr fun _ => by rw [Fin.val_inj,Fin.val_inj,Prod.ext_iff])).congr
  intro i
  rw [← exact_orbit _ _ _ (hl i),List.exists_mem_iff_get]

end GI.RAM.Auxiliary.SingleExponential.PairOrbit
