module

public import GITheory.Group.Height.Outer.Geck.Bruhat.Automorphism
public import GITheory.Group.Height.Outer.Geck.Torus.Fixed
public import GITheory.Group.Height.Outer.Opposite.Sylow

@[expose] public section

/-!
# The pair stabilizer

The positive group is Sylow by its normalizer and the order of the
torus. Inner adjustments can therefore restore both groups. With
square characters, all these adjusted automorphisms also preserve
the negative group.
-/

namespace GI.Geck.Bruhat.Datum

open Subgroup GI.Height.OuterBudget.Opposite

variable {G ι : Type*} [Group G] (D : Datum G ι)

theorem generation (gen : D.Generated) : (⨆ i, D.X i) = ⊤ := by
  apply top_unique
  rw [← show Subgroup.closure _ = ⊤ from gen]
  apply (Subgroup.closure_le _).mpr
  rintro x ⟨i,hx|hx⟩
  · exact (le_iSup D.X i.val) hx
  exact (le_iSup D.X (D.neg i)) hx

variable {F : ι → Type*} [∀ i, Field (F i)] (w : RootWeights D.H D.X F)

include w in
theorem separated_of_weights (hd : Disjoint D.opposite D.U) : D.Separated := by
  refine ⟨fun i he => w.x_one_ne i ?_,fun i hi => hd.mono_left (D.X_le_opposite hi)⟩
  exact Subgroup.mem_bot.mp (he ▸ w.x_mem i 1)

variable [IsMulCommutative D.H] (h : D.Laws) (sep : D.Separated) (cells : D.Cells)

include h sep cells

theorem pair_onto [Finite G] {p : ℕ} [Fact p.Prime] (hu : IsPGroup p D.U)
    (hp : ¬ p ∣ Nat.card D.H) : Function.Surjective (project D.U D.H) :=
  project_onto (normalize_torus hu hp (D.normalizer_U_of_cells h sep cells))

theorem pair_opposite [∀ i, Finite (F i)]
    (conj : ∃ g, conjSub g D.U = D.opposite) (hd : Disjoint D.opposite D.U)
    (hs : w.Squares) (hq : ∀ i, 4 ≤ Nat.card (F i))
    (cu : (w.reindex (fun i : {i // D.pos i} => i.val)).Coordinates D.U)
    (a : pair D.U D.H) : D.opposite.map a.val.toMonoidHom = D.opposite := by
  obtain ⟨hu,ht⟩ := (mem_pair D.U D.H a.val).mp a.property
  have hf := cu.centralizer_of_squares (fun i => hs i.val) (fun i => hq i.val)
  exact D.map_opposite_of_cells h sep (fun _ hx _ hy => setLike_mul_comm hx hy)
    hf conj hd a.val hu ht cells

end GI.Geck.Bruhat.Datum
