module

public import GIReduce.Position.Batches.Regular
public import GIReduce.Position.Batches.Selection.Scan
public import GITheory.Position.Batches.Selection.Class

@[expose] public section

/-!
# Listing a bounded image and recognizing proper subgroups

A regular orbit gives exactly the elements of a generated subgroup.
The iteration bound can be an upper bound on that subgroup alone, even
when the ambient group is too large to enumerate.
-/

namespace GI.Position.Batches.Selection

variable {G : Type*} [Group G] [DecidableEq G]

def listing (s : List G) (cap : ℕ) := Sift.stages (regular G) 1 s cap

theorem listing_nodup (s : List G) (cap : ℕ) : (listing s cap).Nodup :=
  List.Nodup.of_map _ (Sift.stages_nodup (regular G) 1 s cap)

theorem listing_mem [Finite G] (s : List G) (cap : ℕ) (h : Nat.card (listGroup s) ≤ cap)
    (g : G) : g ∈ listing s cap ↔ g ∈ listGroup s := by
  refine ⟨Sift.stages_inside (regular G) 1 s cap g,fun hg => ?_⟩
  have hh : (regular G).act 1 g ∈ Sift.reached (regular G) 1 s cap := by
    by_contra hn
    have hc := Sift.strict_growth (regular G) 1 s hg cap hn
    rw [Sift.reached_card] at hc
    let f : {x // x ∈ listing s cap} → listGroup s :=
      fun x => ⟨x.val,Sift.stages_inside (regular G) 1 s cap _ x.property⟩
    have hi : Function.Injective f := fun _ _ he => Subtype.ext (congrArg (fun x : listGroup s => x.val) he)
    have hu := Nat.card_le_card_of_injective f hi
    rw [show Nat.card {x // x ∈ listing s cap} = (listing s cap).length by
      let e := Equiv.subtypeEquivRight (fun x => (List.mem_toFinset (l := listing s cap)
        (a := x)).symm)
      rw [Nat.card_congr e,Nat.card_eq_fintype_card,Fintype.card_coe,List.toFinset_card_of_nodup
        (listing_nodup s cap)]] at hu
    exact hc.not_ge (hu.trans h)
  obtain ⟨r,hr,he⟩ := (Sift.mem_reached _ _ _).mp hh
  exact mul_left_cancel (show 1*r = 1*g from he) ▸ hr

theorem listing_length [Finite G] (s : List G) (cap : ℕ) (h : Nat.card (listGroup s) ≤ cap) :
    (listing s cap).length = Nat.card (listGroup s) := by
  let e : listGroup s ≃ ↥(listing s cap).toFinset :=
    Equiv.subtypeEquivRight (fun _ => ((listing_mem s cap h _).symm.trans List.mem_toFinset.symm))
  rw [Nat.card_congr e,Nat.card_eq_fintype_card,Fintype.card_coe,List.toFinset_card_of_nodup
    (listing_nodup s cap)]

variable [Fintype G]

def elements (s : List G) := listing s (Fintype.card G)

theorem listed (s : List G) (g : G) : g ∈ elements s ↔ g ∈ listGroup s :=
  listing_mem s _ ((listGroup s).card_le_card_group.trans_eq Nat.card_eq_fintype_card) g

theorem size (s : List G) : (elements s).length = Nat.card (listGroup s) :=
  listing_length s _ ((listGroup s).card_le_card_group.trans_eq Nat.card_eq_fintype_card)

def proper (s : List G) : Bool := decide ((elements s).length ≠ Fintype.card G)

theorem proper_iff (s : List G) : proper s ↔ listGroup s ≠ ⊤ := by
  rw [proper,decide_eq_true_eq,size,← Nat.card_eq_fintype_card]
  exact not_congr (Subgroup.card_eq_iff_eq_top _)

end GI.Position.Batches.Selection
