module

public import GITheory.Vector.Source.Atoms.Bounds

@[expose] public section

/-!
# The subgroup used for a coordinate branch

First fix the large slots under their permutation action. Then impose
the atom observations on that kernel. Both tests are performed on the
original group, so correlations between local coordinates are preserved.
-/

namespace GI.Vector.Source.Atoms

open Equiv

variable {H I : Type} [Group H] {Ω : I → Type} [∀ i, DecidableEq (Ω i)]
    [∀ i, Fintype (Ω i)] (B : ∀ i, Fin 4 → Finset (Ω i))
    (J : ∀ i, Subgroup (Perm (Ω i))) (f : H →* Perm I)
    (p : ∀ i, f.ker →* formal (B i) (J i))

def branch : Subgroup H := (restrict B J p).map f.ker.subtype

theorem branch_le : branch B J f p ≤ f.ker := by
  rintro _ ⟨x,_,rfl⟩
  exact x.property

theorem branch_fixed (g : branch B J f p) :
    (⟨g.val,branch_le B J f p g.property⟩ : f.ker) ∈ restrict B J p := by
  obtain ⟨x,hx,he⟩ := g.property
  have e : x = ⟨g.val,branch_le B J f p g.property⟩ := Subtype.ext he
  exact e ▸ hx

def branchEquiv : branch B J f p ≃* restrict B J p where
  toFun g := ⟨⟨g.val,branch_le B J f p g.property⟩,branch_fixed B J f p g⟩
  invFun x := ⟨x.val.val,⟨x.val,x.property,rfl⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

def branchProduct (hJ : ∀ i, alternatingGroup (Ω i) ≤ J i) :
    branch B J f p →* ∀ i, Product (B i) :=
  (onProduct B J p hJ).comp (branchEquiv B J f p).toMonoidHom

variable [Fintype I]

theorem branch_index :
    (branch B J f p).index ≤ (Fintype.card I).factorial * 2 ^ (70 * Fintype.card I) := by
  rw [branch,Subgroup.index_map_subtype,Subgroup.index_ker f,mul_comm]
  refine Nat.mul_le_mul ?_ (restrict_index B J p)
  exact (Subgroup.card_le_card_group f.range).trans_eq (by rw [Nat.card_perm,Nat.card_eq_fintype_card])

theorem branch_fee {d m : ℕ} {h : I → ℕ}
    (hl : 2 ^ Fintype.card I ≤ m ^ 2) (hlarge : ∀ i, d+2 < 2 ^ (letters (B i)).card)
    (hb : ∀ i j, 2 ^ (B i j).card ≤ h i ^ 32) (hh : ∏ i, h i ≤ m)
    (hm : Nat.log 2 m ≤ d ^ 5) : (branch B J f p).index ≤ m ^ 838 :=
  (branch_index B J f p).trans (large_fee hl (large_count B hlarge hb hh) hm)

variable [DecidableEq I]

def chosen (g : H) : Bool :=
  if h : ∀ i, f g i = i then passes B J p ⟨g,MonoidHom.mem_ker.mpr (Perm.ext h)⟩ else false

theorem chosen_iff (g : H) : chosen B J f p g = true ↔ g ∈ branch B J f p := by
  unfold chosen
  split
  · rename_i h
    rw [passes_iff]
    constructor
    · exact fun h' => ⟨_,h',rfl⟩
    rintro ⟨x,hx,he⟩
    have e : x = ⟨g,MonoidHom.mem_ker.mpr (Perm.ext h)⟩ := Subtype.ext he
    exact e ▸ hx
  · rename_i h
    exact iff_of_false (by decide) fun hg => h fun i =>
      DFunLike.congr_fun (MonoidHom.mem_ker.mp (branch_le B J f p hg)) i

end GI.Vector.Source.Atoms
