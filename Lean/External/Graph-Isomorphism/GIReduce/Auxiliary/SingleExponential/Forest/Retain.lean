module

public import GIReduce.Auxiliary.SingleExponential.Forest.History

@[expose] public section

/-!
# Same-letter subproblems on the retained tree

An entry at a prescribed movement uses the stabilizer as its whole group.
The given movement is already absorbed into the target. The new frame
has identity translate and keeps the parent forest, even for a proper
stabilizer with a different generator list.
-/

noncomputable section
set_option autoImplicit false

namespace GI.Auxiliary.SingleExponential.Recursion

open Forest

variable {q : Instance} (L : Subgroup q.G) (S : Set L) (hS : TernaryClosed S)
    (m : ℕ) (hm : 0 < m)

abbrev Instance.onSubgroup (q : Instance) (L : Subgroup q.G) (S : Set L)
    (hS : TernaryClosed S) (m : ℕ) (hm : 0 < m) : Instance where
  G := L
  X := q.X
  π := q.π.comp L.subtype
  D := ⟨q.D.letters,q.D.inj.comp L.subtype_injective⟩
  T := S
  ht := hS
  M := m
  hM := hm

namespace Frame

variable (x : Frame history q) (h : L ≤ x.K) (l : List L) (hl : listGroup l = ⊤)

private theorem image :
    (⊤ : Subgroup L).map (q.π.comp L.subtype) = L.map q.π := by
  rw [← Subgroup.map_map, Subgroup.map_top, Subgroup.subtype_range]

def retain : Frame history (q.onSubgroup L S hS m hm) :=
  make (B := history) (q := q.onSubgroup L S hS m hm) ⊤ l hl 1 x.forest (by
    change (⊤ : Subgroup L).map (q.π.comp L.subtype) ≤ (tree x).aut
    rw [image (q := q) L]
    exact (Subgroup.map_mono (f := q.π) h).trans (show group x ≤ (tree x).aut from x.valid))

theorem inherited_of_bounds {q' : Instance} [Finite q.G] [Finite q'.G] (y : Frame history q')
    (eq : q'.degree = q.degree)
    (mass : GI.Height.mass y.K ≤ GI.Height.mass x.K)
    (tree : history.bank q' y.K y.forest ≤ history.bank q x.K x.forest) :
    x.size.Inherited y.size :=
  ⟨eq,mass,tree⟩

theorem inherited :
    x.size.Inherited (retain (q := q) L S hS m hm x h l hl).size := by
  let : Finite q.G := q.D.finite
  refine inherited_of_bounds x _ rfl ?_ ?_
  · change GI.Height.mass (⊤ : Subgroup L) ≤ GI.Height.mass x.K
    exact (GI.Height.mass.mono (⊤ : Subgroup L)).trans (Size.mass_le h)
  · change (tree x).bank ((⊤ : Subgroup L).map (q.π.comp L.subtype)) ≤
      (tree x).bank (group x)
    rw [image (q := q) L]
    exact (Tree.Refines.cut (tree x) (Subgroup.map_mono (f := q.π) h)).mono

theorem retained_solutions :
    (retain (q := q) L S hS m hm x h l hl).solutions = S :=
  Set.inter_eq_self_of_subset_left (fun _ _ => Subgroup.mem_top _)

end Frame

end GI.Auxiliary.SingleExponential.Recursion
