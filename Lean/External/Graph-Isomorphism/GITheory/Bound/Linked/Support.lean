module

public import GITheory.Bound.Linked.Source

@[expose] public section

/-!
# Independent kernel actions on active fibers

The off-fiber stabilizer fixes all other active fibers pointwise.
Points outside the active union may move arbitrarily. The common
pointwise kernel remains present, even for an empty index set.
-/

namespace GI.Faithful.Linked.System

variable {G Q I X C : Type*} [Group G] [Group Q] (S : System G Q I X)

def active : Set X := {x | ∃ i, x ∈ S.fiber i}

def outside (i : I) : Set X := {x | ∃ j, j ≠ i ∧ x ∈ S.fiber j}

def fixing (A : Set X) : Subgroup G where
  carrier := {g | S.top g = 1 ∧ ∀ x ∈ A, S.points.act x g = x}
  one_mem' := ⟨map_one _,fun x _ => S.points.act_one x⟩
  mul_mem' := by
    rintro g h ⟨hg,hg'⟩ ⟨hh,hh'⟩
    exact ⟨by rw [map_mul,hg,hh,one_mul],fun x hx => by rw [S.points.act_mul,hg' x hx,hh' x hx]⟩
  inv_mem' := by
    rintro g ⟨hg,hg'⟩
    exact ⟨by rw [map_inv,hg,inv_one],fun x hx => (S.points.act_eq_iff _ _ _).mp (hg' x hx)⟩

abbrev supported (i : I) := S.fixing (S.outside i)

abbrev invisible := S.fixing S.active

def Independent : Prop :=
  ∀ i (g : G), S.top g = 1 → ∃ h ∈ S.supported i,
    ∀ x ∈ S.fiber i, S.points.act x g = S.points.act x h

theorem preserve {g : G} (hg : S.top g = 1) {i : I} {x : X}
    (hx : x ∈ S.fiber i) : S.points.act x g ∈ S.fiber i := by
  exact S.relocate (by rw [hg,S.rows.act_one]) hx

theorem fixes_others {i j : I} {g : G} (hg : g ∈ S.supported i)
    (hne : j ≠ i) {x : X} (hx : x ∈ S.fiber j) : S.points.act x g = x :=
  hg.2 x ⟨j,hne,hx⟩

variable (a : X → C)

theorem invisible_le : S.invisible ≤ S.source a ⊓ S.top.ker :=
  fun _ hg => ⟨fun i x hx => congrArg a (hg.2 x ⟨i,hx⟩).symm,hg.1⟩

theorem supported_le (i : I) :
    S.localSource a i ⊓ S.supported i ≤ S.source a ⊓ S.top.ker := by
  rintro g ⟨hg,hs⟩
  refine ⟨?_,hs.1⟩
  intro j x hx
  by_cases h : j = i
  · subst j
    exact hg.2 x hx
  rw [S.fixes_others hs h hx]

theorem kernel_le_local (i : I) : S.source a ⊓ S.top.ker ≤ S.localSource a i := by
  rintro g ⟨hg,hs⟩
  exact ⟨by rw [show S.top g = 1 from hs,S.rows.act_one], hg i⟩

variable (f : I → G) (hf : ∀ i, f i ∈ S.supported i)

include hf

theorem combine_top (l : List I) : S.top (l.map f).prod = 1 := by
  induction l with
  | nil => exact map_one _
  | cons i l ih => rw [List.map_cons,List.prod_cons,map_mul,(hf i).1,ih,one_mul]

theorem combine_outside (l : List I) {i : I} (hi : i ∉ l) {x : X}
    (hx : x ∈ S.fiber i) : S.points.act x (l.map f).prod = x := by
  induction l with
  | nil => exact S.points.act_one x
  | cons j l ih =>
    obtain ⟨he,hl⟩ := not_or.mp (mt List.mem_cons.mpr hi)
    rw [List.map_cons,List.prod_cons,S.points.act_mul,S.fixes_others (hf j) he hx,ih hl]

theorem combine_inside (l : List I) (hn : l.Nodup) {i : I} (hi : i ∈ l) {x : X}
    (hx : x ∈ S.fiber i) : S.points.act x (l.map f).prod = S.points.act x (f i) := by
  induction l with
  | nil => contradiction
  | cons j l ih =>
    obtain ⟨hj,hl⟩ := List.nodup_cons.mp hn
    rw [List.map_cons,List.prod_cons,S.points.act_mul]
    by_cases h : i = j
    · subst j
      exact S.combine_outside f hf l hj (S.preserve (hf i).1 hx)
    rw [S.fixes_others (hf j) h hx]
    exact ih hl ((List.mem_cons.mp hi).resolve_left h)

end GI.Faithful.Linked.System
