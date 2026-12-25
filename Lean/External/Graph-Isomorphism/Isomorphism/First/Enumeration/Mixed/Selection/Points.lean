module

public import Isomorphism.First.Enumeration.Mixed.Selection.Replay

@[expose] public section

/-!
# Position lists in the original numbering
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.Selector

open Formula Image Mixed.Cover GI.Selection GI.Tables GI.Position.Equalizer
open GI.RAM.First.Quartic.LabelScheme GI.Faithful

namespace World

variable (u : World) (x : u.B.X) (g : u.G)

abbrev key := codeFin ∘ u.B.rank

abbrev groupRow := Tables.Roster.orbit u.ρ u.gens u.generated x

abbrev places := Sift.orbitReps u.ρ x u.gens

theorem rank_field : field (u.key x) 0 = (u.B.rank x).val := by
  change field (Codec.nat.put (u.B.rank x).val) 0 = _
  simpa only [List.append_nil] using field_zero _ []

theorem image : u.B.rank (u.ρ.act x g) = (u.perm g)⁻¹ (u.B.rank x) := by
  apply u.B.slot.injective
  rw [u.moved]
  change u.B.rank.symm (u.B.rank _) = u.ρ.act (u.B.rank.symm (u.B.rank _)) _
  rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply]

theorem position (j : Fin u.B.n) : u.B.rank (u.B.slot j) = j :=
  u.B.rank.apply_symm_apply _

theorem image_eq (g k : u.G) :
    ((u.perm g)⁻¹ (u.B.rank x)).val = ((u.perm k)⁻¹ (u.B.rank x)).val ↔
      u.ρ.act x g = u.ρ.act x k := by
  rw [← u.image,← u.image,Fin.val_inj,u.B.rank.injective.eq_iff]

end World

variable {α β : Type} {Γ : Context α} {Δ : Context β} {u : α → World}
    {l : ∀ i, List (u i).B.X} {x : ∀ i, (u i).B.X}

abbrev Point (Γ : Context α) (u : α → World) (x : ∀ i, (u i).B.X) :=
  Num Γ (fun i => ((u i).B.rank (x i)).val)

def Points (Γ : Context α) (u : α → World) (l : ∀ i, List (u i).B.X) :=
  Archive.Visible Γ (fun i => (u i).key) l

namespace Points

variable (h : Points Γ u l)
include h

theorem pull (e : β → α) (k : Γ.Key → Δ.Key) (he : ∀ j i, Δ.val (k j) i = Γ.val j (e i)) :
    Points Δ (u ∘ e) (fun i => l (e i)) :=
  Archive.Visible.pull h e k he

theorem liftFin (n : α → ℕ) : Points (Γ.bindFin n) (u ∘ Sigma.fst) (fun z => l z.1) :=
  h.pull Sigma.fst some (fun _ _ => rfl)

theorem count : Num Γ (fun i => (l i).length) := Archive.Visible.count h

theorem get (j : ∀ i, Fin (l i).length) (hj : Num Γ (fun i => (j i).val)) :
    Point Γ u (fun i => (l i).get (j i)) :=
  (Archive.Visible.get h j hj).headField.congr fun i => (u i).rank_field _

theorem all : Point (Γ.bindFin (fun i => (l i).length)) (u ∘ Sigma.fst)
    (fun z => (l z.1).get z.2) :=
  (Archive.Visible.entries h).headField.congr fun z => (u z.1).rank_field _

omit h in
theorem equal {y : ∀ i, (u i).B.X} (hx : Point Γ u x) (hy : Point Γ u y) :
    Num Γ (fun i => bit (x i = y i)) :=
  (bit_eq_num hx hy).congr fun i => by rw [Fin.val_inj,(u i).B.rank.injective.eq_iff]

theorem subset (n : Num Γ (fun i => (u i).B.n)) :
    Shown Γ (fun i => (u i).B) (fun i => (l i).toFinset) := by
  let k := fun i => (u i).B.n
  let m := fun z : Σ i, Fin (k i) => (l z.1).length
  have b : Point (Γ.bindFin k) (u ∘ Sigma.fst) (fun z => (u z.1).B.slot z.2) :=
    (Num.finIndex Γ k).congr fun z => congrArg Fin.val ((u z.1).position z.2).symm
  apply Shown.make n
  apply (bit_exists (Γ := Γ.bindFin k) (n := m)
    (q := fun z j => (l z.1).get j = (u z.1).B.slot z.2) (h.count.liftFin k)
    (equal (h.liftFin k).all (b.liftFin m))).congr
  intro z
  rw [List.mem_toFinset,List.mem_iff_get]

end Points

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.Selector
