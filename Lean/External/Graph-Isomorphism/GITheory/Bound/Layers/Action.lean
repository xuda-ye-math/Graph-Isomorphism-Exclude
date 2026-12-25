module

public import GITheory.Bound.Cyclic.Affine
public import GITheory.Position.Equalizer.Agreement

@[expose] public section

/-!
# Marked identities in a permuted kernel

Suppose two elements of a wreath product agree after applying the
same homomorphism to each local coordinate. The affine action on one
copy of its kernel per coordinate is defined for every such pair.
The two elements agree exactly when the action on the identity marks
equals that of the diagonal pair.
-/

namespace GI.Faithful.Layer

open GI.Position GI.Position.Batches GI.Position.Equalizer

variable {G H S : Type} [Group G] [Group H] [Group S] {q : ℕ}
    (p : S →* Wreath G (Fin q)) (f : G →* H)

abbrev upper := (Wreath.map (Fin q) f).comp p

def matched := equalPairs (upper p f) (upper p f)

theorem matched_iff (z : S × S) : z ∈ matched p f ↔ upper p f z.1 = upper p f z.2 := Iff.rfl

def diagonal : matched p f →* matched p f where
  toFun z := ⟨(z.val.1,z.val.1),rfl⟩
  map_one' := rfl
  map_mul' _ _ := rfl

variable (z : matched p f)

theorem outer : (p z.val.1).outer = (p z.val.2).outer := by
  have h := congrArg Wreath.outer ((matched_iff p f _).mp z.property)
  exact h

theorem difference (i : Fin q) :
    (p z.val.1).base i * ((p z.val.2).base i)⁻¹ ∈ f.ker := by
  rw [MonoidHom.mem_ker,map_mul,map_inv,mul_inv_eq_one]
  exact congrFun (congrArg Wreath.base ((matched_iff p f _).mp z.property)) i

def motion : matched p f →* Wreath (Equiv.Perm f.ker) (Fin q) where
  toFun a := ⟨fun i => AffinePair.perm f.ker (difference p f a i),(p a.val.1).outer⟩
  map_one' := by
    apply Wreath.ext
    · funext i
      apply Equiv.ext
      intro y
      apply Subtype.ext
      change (p 1).base i * y.val * ((p 1).base i)⁻¹ = y.val
      simp
    change (p 1).outer = _
    simp
  map_mul' a b := by
    apply Wreath.ext
    · funext i
      apply Equiv.ext
      intro y
      apply Subtype.ext
      change (p (a.val.1 * b.val.1)).base i * y.val * ((p (a.val.2 * b.val.2)).base i)⁻¹ =
        (p a.val.1).base i * ((p b.val.1).base ((p a.val.1).outer⁻¹ i) * y.val *
          ((p b.val.2).base ((p a.val.1).outer⁻¹ i))⁻¹) * ((p a.val.2).base i)⁻¹
      rw [map_mul,map_mul,Wreath.mul_base,Wreath.mul_base,← outer p f a]
      simp only [mul_inv_rev,mul_assoc]
    change (p (a.val.1*b.val.1)).outer = (p a.val.1).outer * (p b.val.1).outer
    rw [map_mul,Wreath.mul_outer]

abbrev Points (q : ℕ) := Fin q × f.ker

def action : RightAction (matched p f) (Points f q) :=
  (Wreath.action (Fin q) (RightAction.ofPerm (MonoidHom.id _))).comap (motion p f)

def marks (q : ℕ) : Finset (Points f q) :=
  Finset.univ.map ⟨fun i => (i,1),fun _ _ h => congrArg Prod.fst h⟩

theorem marks_card : (marks f q).card = q := by simp [marks]

theorem mem_marks (x : Points f q) : x ∈ marks f q ↔ x.2 = 1 := by
  constructor
  · intro hx
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hx
    rfl
  obtain ⟨i,v⟩ := x
  change v = 1 → _
  rintro rfl
  exact Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩

theorem action_mark (i : Fin q) :
    (action p f).act (i,1) z = ((p z.val.1).outer⁻¹ i,1) ↔
      (p z.val.1).base i = (p z.val.2).base i := by
  change ((p z.val.1).outer⁻¹ i, (AffinePair.perm f.ker (difference p f z i))⁻¹ 1) = _ ↔ _
  rw [Prod.mk.injEq,and_iff_right rfl,Equiv.Perm.inv_eq_iff_eq,eq_comm,AffinePair.fixes_one]

theorem diagonal_mark (i : Fin q) :
    (action p f).act (i,1) (diagonal p f z) = ((p z.val.1).outer⁻¹ i,1) :=
  (action_mark p f _ i).mpr rfl

def target : matched p f →* Wreath Unit (Points f q) :=
  (Wreath.blockMap _ _).comp (action p f).toPerm

theorem preserves : (subsets (target p f)).act (marks f q) (diagonal p f z) = marks f q := by
  ext x
  rw [subsets_mem]
  change (action p f).toPerm _ x ∈ _ ↔ _
  constructor
  · intro h
    have he := (mem_marks f _).mp h
    generalize hy : (action p f).toPerm (diagonal p f z) x = y at he
    obtain ⟨i,v⟩ := y
    change v = 1 at he
    subst v
    rw [← Equiv.Perm.inv_eq_iff_eq.mpr hy.symm,RightAction.inv_toPerm_apply,diagonal_mark]
    exact (mem_marks f _).mpr rfl
  · intro h
    obtain ⟨i,v⟩ := x
    have hv : v = 1 := (mem_marks f _).mp h
    subst v
    change (action p f).act _ (diagonal p f z)⁻¹ ∈ _
    rw [← map_inv,diagonal_mark]
    exact (mem_marks f _).mpr rfl

theorem test : agrees (target p f) (marks f q) (diagonal p f z,z) ↔
    p z.val.1 = p z.val.2 := by
  rw [agrees,WreathAction.lock_iff]
  have he (x : Points f q) :
      (target p f (diagonal p f z*z⁻¹)).outer x = x ↔
        (action p f).act x z = (action p f).act x (diagonal p f z) := by
    change (action p f).toPerm (diagonal p f z*z⁻¹) x = x ↔ _
    rw [map_mul,map_inv,Equiv.Perm.mul_apply,← Equiv.Perm.eq_inv_iff_eq,
      RightAction.inv_toPerm_apply,RightAction.inv_toPerm_apply]
  constructor
  · intro h
    apply Wreath.ext _ (outer p f z)
    funext i
    apply (action_mark p f z i).mp
    rw [← diagonal_mark p f z i,← he]
    exact (h _ ((mem_marks f _).mpr rfl)).1
  intro h x hx
  obtain ⟨i,v⟩ := x
  have hv : v = 1 := (mem_marks f _).mp hx
  subst v
  refine ⟨(he _).mpr ?_,rfl⟩
  rw [diagonal_mark,action_mark,h]

end GI.Faithful.Layer
