module

public import GIReduce.Bound.Cut.Extension

@[expose] public section

/-!
# Generators for the extended permutation group

There are at most s³ possible single-block generators. Combining them
with the ambient generators and sifting gives quadratic-size lists for
the extension and the whole kernel.
-/

namespace GI.Faithful.Terminal

open GI.Bound GI.Service

variable {d : ℕ} {x : Input d} {p : Monomial} (t : Terminal x p)

def single (a : Fin t.m) : t.K →* t.extended :=
  t.join.comp (MonoidHom.mulSingle (fun _ => t.K) a)

def singleGens (a : Fin t.m) :=
  (fullList t.K t.gens t.generated).map (t.single a)

theorem single_generated (a : Fin t.m) :
    listGroup (t.singleGens a) = (t.single a).range := by
  rw [singleGens, listGroup_map, fullList_eq, Subgroup.map_top]

theorem single_length (a : Fin t.m) : (t.singleGens a).length = t.gens.length := by
  rw [singleGens,List.length_map, fullList, liftList_length]

def allGens := (List.finRange t.m).flatMap t.singleGens

theorem all_length : t.allGens.length ≤ x.degree^3 := by
  simp only [allGens,List.length_flatMap,t.single_length,List.map_const',
    List.sum_replicate, List.length_finRange, smul_eq_mul]
  rw [show x.degree^3 = x.degree * x.degree^2 from by ring]
  exact Nat.mul_le_mul t.length t.short

theorem single_le_all (a : Fin t.m) : (t.single a).range ≤ listGroup t.allGens := by
  rw [← t.single_generated]
  apply Subgroup.closure_mono
  exact fun b hb => List.mem_flatMap.mpr ⟨a,List.mem_finRange _,hb⟩

theorem bounded_assignment (l : List (Fin t.m)) (f : Fin t.m → t.K)
    (hf : ∀ i, i ∉ l → f i = 1) : t.join f ∈ listGroup t.allGens := by
  induction l generalizing f with
  | nil =>
    have he : f = 1 := funext fun i => hf i (List.not_mem_nil)
    rw [he, map_one]
    exact Subgroup.one_mem _
  | cons a l ih =>
    let z := (Pi.mulSingle a (f a) : Fin t.m → t.K)
    have hz : t.join z ∈ listGroup t.allGens := t.single_le_all a ⟨f a,rfl⟩
    have h' : t.join (z⁻¹ * f) ∈ listGroup t.allGens := by
      apply ih
      intro i hi
      by_cases he : i = a
      · subst i
        simp [z]
      simp [z,Pi.mulSingle_eq_of_ne he,hf i (by simp [he,hi])]
    simpa only [← map_mul, mul_inv_cancel_left] using (listGroup t.allGens).mul_mem hz h'

theorem all_generated : listGroup t.allGens = t.topMap.ker := by
  rw [t.topMap_ker]
  apply le_antisymm
  · rw [listGroup,Subgroup.closure_le]
    intro b hb
    obtain ⟨a,_,ha⟩ := List.mem_flatMap.mp (show b ∈ t.allGens from hb)
    obtain ⟨g,_,rfl⟩ := List.mem_map.mp ha
    exact ⟨_,rfl⟩
  · rintro _ ⟨f,rfl⟩
    exact t.bounded_assignment (List.finRange t.m) f fun i hi => (hi (List.mem_finRange i)).elim

def raw := t.allGens ++ x.cover.generators.map t.embed

theorem raw_length : t.raw.length ≤ x.degree^3 + x.degree^2 := by
  rw [raw,List.length_append,List.length_map]
  exact Nat.add_le_add t.all_length x.compact.1

theorem raw_generated : listGroup t.raw = ⊤ := by
  rw [raw,listGroup_append,t.all_generated,t.topMap_ker,listGroup_map,
    x.cover.generated,Subgroup.map_top]
  rw [Subgroup.eq_top_iff']
  intro e
  obtain ⟨f,g,rfl⟩ := t.split e
  exact Subgroup.mul_mem _ (Subgroup.mem_sup_left (show t.join f ∈ t.join.range from ⟨_,rfl⟩))
    (Subgroup.mem_sup_right (show t.embed g ∈ t.embed.range from ⟨_,rfl⟩))

def member := Sift.fastMember (RightAction.ofPerm t.extended.subtype) (List.finRange x.degree)

theorem member_spec : MembershipSpec t.member := by
  apply Sift.fastMember_correct _ _ _ List.mem_finRange
  rw [RightAction.toPerm_ofPerm]
  exact t.extended.subtype_injective

def shorten := compressWith t.member

theorem shorten_eq (s : List t.extended) : listGroup (t.shorten s) = listGroup s :=
  listGroup_compressWith t.member_spec s

theorem shorten_length (s : List t.extended) : (t.shorten s).length ≤ x.degree^2 := by
  simpa only [shorten,Nat.card_fin, pow_two] using
    compressWith_length t.extended.subtype t.extended.subtype_injective t.member_spec s

def cover : Cover (Fin x.degree) where
  group := t.extended
  generators := t.shorten t.raw
  generated := (t.shorten_eq _).trans t.raw_generated
  denominator := ⊥
  normal := Subgroup.normal_bot
  relations := []
  denominator_generated := by simp [listGroup]

end GI.Faithful.Terminal
