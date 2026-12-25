module

public import GITheory.Table.Label.Letters
public import GITheory.Group.Simple.Alternating.Support

@[expose] public section

/-!
# Letter marks for a stabilizer of a simple product

For each coordinate test membership of three-cycles supported in
that coordinate alone. The marked letters are carried to each other
by the normalizer. Every inner automorphism fixing them arises from
an element of the subgroup.
-/

namespace GI.Tables.Label.Marks

open GI.Simple GI.Tables.Label.Columns GI.Tables.Label.Decode

variable {a v : ℕ}

theorem combine {T : Type} [Group T] {V : Subgroup (Fin a → T)}
    (y : Fin a → T) (h : ∀ i, Factors.single i (y i) ∈ V) : y ∈ V := by
  have hr : ∀ s : Finset (Fin a), (fun i => if i ∈ s then y i else 1) ∈ V := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp; exact V.one_mem
    | @insert i s hi ih =>
      have he : (fun j => if j ∈ insert i s then y j else 1) =
          Factors.single i (y i) * (fun j => if j ∈ s then y j else 1) := by
        funext j
        rw [Pi.mul_apply]
        by_cases hj : j = i
        · subst j
          simp [hi,Factors.single_apply]
        · have h1 : Factors.single i (y i) j = 1 := Pi.mulSingle_eq_of_ne hj _
          simp [hj,h1]
      exact he ▸ V.mul_mem (h i) ih
  simpa using hr Finset.univ

variable (U : Subgroup (Fin a → Alt v))

def piece (i : Fin a) := U.comap (Factors.single i)

variable [DecidablePred (· ∈ U)]

instance (i : Fin a) : DecidablePred (· ∈ piece U i) :=
  fun g => inferInstanceAs (Decidable (Factors.single i g ∈ U))

def marked : Finset (Fin (a * v)) :=
  Finset.univ.filter fun y => point y ∈ Support.active (piece U (column y))

theorem mem (y : Fin (a * v)) :
    y ∈ marked U ↔ point y ∈ Support.active (piece U (column y)) := by
  rw [marked,Finset.mem_filter,and_iff_right (Finset.mem_univ _)]

theorem mem_tag (i : Fin a) (x : Fin v) :
    tag i x ∈ marked U ↔ x ∈ Support.active (piece U i) := by
  rw [mem,point_tag,column_tag]

theorem thin {n : ℕ} (hb : ∀ i, (piece U i).index ≤ n) (i : Fin a) :
    ((marked U).filter fun y => column y = i).card ≤ 20 * (1 + Nat.clog 2 n) := by
  apply le_trans _ ((Support.active_card (piece U i)).trans
    (Nat.mul_le_mul_left 20 (Nat.add_le_add_left (Nat.clog_mono_right 2 (hb i)) 1)))
  apply Finset.card_le_card_of_injOn point
  · intro y hy
    obtain ⟨ha,he⟩ := Finset.mem_filter.mp hy
    exact he ▸ (mem U y).mp ha
  · intro x hx y hy he
    have hx' : column x = i := (Finset.mem_filter.mp hx).2
    have hy' : column y = i := (Finset.mem_filter.mp hy).2
    exact (tag_point x).symm.trans ((congrArg₂ tag (hx'.trans hy'.symm) he).trans (tag_point y))

variable {H : Type} [Group H] (hv : 7 ≤ v)
    [IsSimpleGroup (Alt v)] [Group.IsPerfect (Alt v)]
    (δ : H →* MulAut (Fin a → Alt v))

omit [DecidablePred (· ∈ U)] in
theorem piece_map (g : H) (hg : ∀ y, y ∈ U ↔ δ g⁻¹ y ∈ U) (i : Fin a) :
    (piece U i).map (MulAut.conjNormal (Letters.letter hv δ i g)).toMonoidHom =
      piece U (Letters.next hv δ i g) := by
  rw [Letters.letter_correct]
  let f := Factors.transport δ (Letters.marker hv) (Letters.marker_ne hv) i g
  ext z
  obtain ⟨x,rfl⟩ := f.surjective z
  change f.toMonoidHom x ∈ (piece U i).map f.toMonoidHom ↔ _
  rw [Subgroup.mem_map_iff_mem (f := f.toMonoidHom) f.injective]
  have he := hg (Factors.single i x)
  rw [Factors.single_image δ (Letters.marker hv) (Letters.marker_ne hv)] at he
  exact he

theorem stable (g : H) (hg : ∀ y, y ∈ U ↔ δ g⁻¹ y ∈ U) :
    ∀ y ∈ marked U, (Letters.points hv δ).act y g ∈ marked U := by
  intro y
  obtain ⟨i,x,rfl⟩ := exists_tag y
  rw [mem_tag,Letters.points_tag,mem_tag,
    ← Support.equivariant _ _ _ (piece_map U hv δ g hg i)]
  exact fun hx => Finset.mem_map.mpr ⟨x,hx,rfl⟩

theorem detect (g : H) (y : Fin a → Alt v) (he : δ g = MulAut.conj y)
    (hg : g ∈ (Letters.points hv δ).atPoints (marked U)) : y ∈ U := by
  apply combine y
  intro i
  change y i ∈ piece U i
  apply Support.fix_mem
  intro x hx
  have h := (RightAction.mem_atPoints _ _ g).mp hg _ ((mem_tag U i x).mpr hx)
  rw [Letters.points_inner hv δ g y he] at h
  exact ((y i).val.symm_apply_eq.mp ((tag_injective i) h)).symm

end GI.Tables.Label.Marks
