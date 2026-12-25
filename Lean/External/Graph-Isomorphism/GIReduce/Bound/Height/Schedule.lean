module

public import GIReduce.Bound.Height.Compute
public import GITheory.Group.Height.Bands.Schedule

@[expose] public section

/-!
# Computing the three parts of a represented layer

Filter the simple quotient list by alternating type II status.
For each nonabelian part start with the relative derived subgroup.
For the center start with the whole cover. The complementary kernels
then cut out exactly the requested part, including the denominator.
-/

namespace GI.Height.Compute

open Service Subgroup Function Vector.Affine.Search

variable {G H X : Type} [Group G] [Group H] {n : ℕ}

theorem late_large (h : late G) : 9 ≤ letters G := by
  obtain ⟨hv,ht⟩ := late_iff.mp h
  obtain ⟨e⟩ := (letters_mem hv).2
  by_contra! hn
  apply ht
  rw [typeI_alt hv e,Alternating.TypeI]
  have hu := Alternating.lower (show 2 ≤ letters G by omega)
  have hm : Alternating.massAt (letters G) ≤ altCost (letters G) := min_le_right _ _
  unfold altCost at hm
  omega

namespace Projection

variable (y : Projection G n) (s : List G) (hs : listGroup s = ⊤)

noncomputable def later : Bool :=
  let t := s.map y.p
  have ht : listGroup t = ⊤ := by
    rw [show t = _ from rfl,listGroup_map,hs,Subgroup.map_top_of_surjective _ y.onto]
  match Detect.recognize y.domain t ht with
  | some v => !decide (Alternating.TypeI v)
  | none => false

theorem later_eq : y.later s hs = late y.T := by
  unfold later
  dsimp only
  split
  · rename_i v hv
    obtain ⟨he,⟨e⟩⟩ := (Detect.recognize_iff _ _ _).mp hv
    have h : 5 ≤ v := by omega
    apply Bool.eq_iff_iff.mpr
    simp [late_iff,typeI_alt h e,letters_eq h e,h]
  rename_i hn
  have he := (Detect.recognize_none _ _ _).mp hn
  exact (Bool.eq_false_iff.mpr (fun h => he.not_ge (late_large h))).symm

end Projection

variable [Fintype X] [DecidableEq X] [DecidableEq G]
    (D : Domain G X) (s : List G) (hs : listGroup s = ⊤)
    (B : Node G (Fintype.card X)) (b : Option Bool)

noncomputable def exclude :=
  (simpleMaps D s hs B).filter fun y => decide (some (y.later s hs) ≠ b)

def base :=
  if b.isSome then NormalList.derived D.ρ D.points s 1 ++ B.gens else s

noncomputable def scheduled := intersect D (base D s B b) (exclude D s hs B b)

theorem scheduled_length : (scheduled D s hs B b).length ≤ Fintype.card X ^ 2 :=
  intersect_short _ _ _

variable (π : G →* H) (hπ : Surjective π) (hk : B.group = π.ker)

include hs hπ hk in
theorem base_iff (x : G) :
    x ∈ listGroup (base D s B b) ↔ (b.isSome → π x ∈ commutator H) := by
  unfold base
  split
  · rename_i h
    have he : (commutator G).map π = commutator H := by
      rw [map_commutator_eq,MonoidHom.range_eq_top.mpr hπ,commutator_def]
    rw [listGroup_append,NormalList.derived_correct _ _ _ D.faithful D.covers hs,Subgroup.derivedSeries_one,
      B.generated,hk,← comap_map_eq,he,Subgroup.mem_comap,imp_iff_right h]
  rename_i h
  rw [hs]
  exact iff_of_true (mem_top _) (fun he => (h he).elim)

include hπ hk in
theorem exclude_iff (x : G) :
    (∀ y ∈ exclude D s hs B b, y.p x = 1) ↔
      ∀ (T : Type) [Group T] [IsSimpleGroup T] [Group.IsPerfect T]
        (p : H →* T), Surjective p → some (late T) ≠ b → p (π x) = 1 := by
  constructor
  · intro h T _ _ _ p hp hb
    obtain ⟨y,hy,e,he⟩ := simpleMaps_complete D s hs B (p.comp π) (hp.comp hπ)
      (fun z hz => MonoidHom.mem_ker.mpr (by
        rw [MonoidHom.comp_apply,MonoidHom.mem_ker.mp (hk.le hz),map_one]))
    have hm : y ∈ exclude D s hs B b := List.mem_filter.mpr ⟨hy,decide_eq_true (by
      rw [y.later_eq,late_congr e]; exact hb)⟩
    exact (he x).symm.trans (by rw [h y hm,map_one])
  intro h y hy
  obtain ⟨hm,hb⟩ := List.mem_filter.mp hy
  obtain ⟨p,he⟩ := Simple.descend π hπ y.p (hk.ge.trans (simpleMaps_sound _ _ _ _ hm))
  have hp : Surjective p := by
    intro t
    obtain ⟨g,rfl⟩ := y.onto t
    exact ⟨π g,he g⟩
  have hne := of_decide_eq_true hb
  rw [y.later_eq] at hne
  exact (he x).symm.trans (h _ p hp hne)

include hπ hk in
theorem scheduled_eq (h : Layer H) :
    listGroup (scheduled D s hs B b) = (piece H b).comap π := by
  ext x
  rw [scheduled,intersect_iff,base_iff _ _ hs _ _ π hπ hk,
    exclude_iff _ _ _ _ _ π hπ hk,Subgroup.mem_comap,h.mem_piece]

end GI.Height.Compute

