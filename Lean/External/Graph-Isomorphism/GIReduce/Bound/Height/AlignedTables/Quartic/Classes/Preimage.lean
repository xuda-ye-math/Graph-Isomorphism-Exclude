module

public import GIReduce.Bound.Height.AlignedTables.Quartic.Classes.Detected

@[expose] public section

/-!
# Numbering a panel restricted to a smaller top

Lift the given generators of the new top through the existing panel.
Adjoining generators of the full kernel gives the exact inverse image.
The resulting action keeps its original degree and the final list is sifted.
-/

namespace GI.Faithful.Linked.Panel

variable {G Q : Type} [Group G] [Group Q] {d m s k n u : ℕ}
    {W : Window Q k n} (P : Panel W G)
    (M : Numbered d m G) (N : Numbered d s Q)
    (U : Subgroup Q) (R : Numbered d u U)

def topLifts : List G :=
  R.gens.map fun v => (M.lifting N P.top).pick v.val

theorem topLifts_image : (listGroup (P.topLifts M N U R)).map P.top = U := by
  have h : (P.topLifts M N U R).map P.top = R.gens.map U.subtype := by
    rw [topLifts,List.map_map]
    exact List.map_congr_left (fun v _ => M.lifted N P.top P.onto v.val)
  rw [← listGroup_map,h,listGroup_map,R.generated,Subgroup.map_top,Subgroup.subtype_range]

def preimageGens : List G :=
  P.topLifts M N U R ++ (M.lifting N P.top).kernel

theorem preimageGens_eq : listGroup (P.preimageGens M N U R) = U.comap P.top := by
  rw [preimageGens,listGroup_append,M.lifting_kernel,← Subgroup.comap_map_eq,
    P.topLifts_image]

def preimageNumbered : Numbered d m (U.comap P.top) :=
  (M.subgroup _ _ (P.preimageGens_eq M N U R)).reduced

theorem preimageNumbered_short :
    (P.preimageNumbered M N U R).gens.length ≤ m^2 :=
  (M.subgroup _ _ (P.preimageGens_eq M N U R)).reduced_bound

end GI.Faithful.Linked.Panel

namespace GI.Faithful.Linked.Presented.Classes

open GI.Height GI.Height.Alignment

variable {G Q : Type} [Group G] [Group Q] [Finite G] [DecidableEq G]
    {d m s k n : ℕ} {x : Presented d m s k n G Q} {Φ : ℝ}
    {S : Schedule x.P Φ} (D : Classes S)

noncomputable def preimage_numbered (U : Subgroup Q) (M : Numbered d s U) :
    Numbered d (s+n) (U.comap D.panel.top) :=
  D.panel.preimageNumbered D.joined.enlargement x.numbered U M

theorem preimage_short (U : Subgroup Q) (M : Numbered d s U) :
    (D.preimage_numbered U M).gens.length ≤ (s+n)^2 :=
  D.panel.preimageNumbered_short D.joined.enlargement x.numbered U M

theorem preimage_complete (U : Subgroup Q) : (D.panel.preimage U).Complete :=
  D.panel.preimage_complete D.complete U

end GI.Faithful.Linked.Presented.Classes
