module

public import GIReduce.Position.Batches.Selection.Assemble
public import GITheory.Position.Batches.Selection.Class
public import GITheory.Group.Simple.Alternating.Transport

@[expose] public section

/-!
# A natural flag without listing the alternating group

For degree at least seven, automorphisms preserve the conjugacy class of
point stabilizers. The point stabilizer and the kernel are computed by
Schreier generators and by fixing every point, respectively. The number
of labels per simple kernel is at most the degree.
-/

namespace GI.Position.Batches.Selection

variable {X : Type*} [Fintype X] [DecidableEq X] (hx : 7 ≤ Nat.card X) (x : X)

def naturalClass : Class (alternatingGroup X) where
  U := MulAction.stabilizer (alternatingGroup X) x
  nonzero := by
    intro he
    have h := (Alternating.point_size (by omega : 4 ≤ Nat.card X) x).1
    rw [he,Subgroup.card_bot] at h
    exact h.not_ge (Nat.factorial_pos _)
  proper := by
    intro he
    have h := (Alternating.point_size (by omega : 4 ≤ Nat.card X) x).2
    rw [he,Subgroup.card_top] at h
    exact lt_irrefl _ h
  stable e := by
    obtain ⟨y,hy⟩ := Alternating.map_stabilizer hx rfl e x
    let _ := alternatingGroup.isPretransitive_of_three_le_card X (by omega)
    obtain ⟨g,rfl⟩ := MulAction.exists_smul_eq (alternatingGroup X) x y
    exact ⟨g,hy.trans (MulAction.stabilizer_smul_eq_stabilizer_map_conj g x)⟩

variable {G P : Type*} [Group G] [Group.IsPerfect G]
  [Fintype P] [DecidableEq P] (ρ : RightAction G P) (ps : List P)
  (hρ : Function.Injective ρ.toPerm) (hp : ∀ p, p ∈ ps)
  (s : List G) (hs : listGroup s = ⊤)
  (σ : RightAction G X) (xs : List X) (hxs : ∀ y, y ∈ xs)
  (h : σ.toPerm.range = alternatingGroup X) {cap : ℕ} (hc : Nat.card X ≤ cap)

def alternating : Supplied G cap :=
  let p := σ.toPerm.codRestrict (alternatingGroup X)
    (fun g => h ▸ (show σ.toPerm g ∈ σ.toPerm.range from ⟨g,rfl⟩))
  have hs' : Function.Surjective p := by
    intro y
    obtain ⟨g,hg⟩ := show y.val ∈ σ.toPerm.range from h.symm ▸ y.property
    exact ⟨g,Subtype.ext hg⟩
  let _ := alternatingGroup.isSimpleGroup (show 5 ≤ Nat.card X by omega)
  let _ := Group.IsPerfect.ofSurjective hs'
  let C := naturalClass hx x
  let D := C.pull p hs' (Group.IsPerfect.not_isMulCommutative _)
  have hk : D.K = σ.toPerm.ker := by
    ext g
    change p g = 1 ↔ σ.toPerm g = 1
    exact ⟨fun he => congrArg Subtype.val he,fun he => Subtype.ext he⟩
  have hv : D.V = σ.stabilizer x := by
    change (MulAction.stabilizer (alternatingGroup X) x).comap p = _
    rw [← Alternating.right_stabilizer_eq]
    ext g
    change (σ.toPerm g)⁻¹ x = x ↔ σ.act x g = x
    rw [RightAction.inv_toPerm_apply]
  have hi : D.V.index ≤ cap := by
    change ((MulAction.stabilizer (alternatingGroup X) x).comap p).index ≤ _
    rw [Subgroup.index_comap_of_surjective _ hs',MulAction.index_stabilizer]
    exact (Set.ncard_le_card _).trans hc
  ⟨D,ρ.kernelList σ ps xs s,Sift.stabilizerList σ x s,by
      rw [hk,RightAction.kernelList_correct _ _ _ _ _ hxs
        (ρ.sum_base_of_faithful _ _ _ hp hρ _),hs,top_inf_eq],
    by rw [hv,Sift.stabilizerList_correct,hs,top_inf_eq],hi⟩

end GI.Position.Batches.Selection
