module

public import GITheory.Group.Maps
public import GITheory.Table.Closure

@[expose] public section

/-!
# One extra coordinate

G1 reduces an intersection in a subgroup of a product to an intersection
in the first projection and a diagonal test in the square of the second.
The first step creates *pairs* of lifts with equal projections. The
second step enforces equality in the other coordinate. Both coordinates
together must distinguish the original group elements.
-/

namespace GI

variable {G H P X : Type*} [Group G] [Group H] [Group P]

/-- Pairs admitted by the two input constraints, aligned on the first
projection. -/
def pairedSet (f : G →* H) (S T : Set G) : Set (G × G) :=
  {p | p.1 ∈ S ∧ p.2 ∈ T ∧ f p.1 = f p.2}

def pairedSubgroup (f : G →* H) (A B : Subgroup G) : Subgroup (G × G) :=
  A.prod B ⊓ equalPairs f f

/-- A representative of the projected intersection can be lifted separately
in the two input cosets. -/
theorem paired_projection (f : G →* H) (S T : Set G) :
    (f.comp (MonoidHom.fst G G)) '' pairedSet f S T = f '' S ∩ f '' T := by
  ext h
  constructor
  · rintro ⟨p, ⟨hs, ht, he⟩, rfl⟩
    exact ⟨⟨p.1, hs, rfl⟩, ⟨p.2, ht, he.symm⟩⟩
  · rintro ⟨⟨x, hx, rfl⟩, ⟨y, hy, he⟩⟩
    exact ⟨(x, y), ⟨hx, hy, he.symm⟩, rfl⟩

theorem paired_projection_cosets (f : G →* H) (A B : Subgroup G) (u v : G) :
    (f.comp (MonoidHom.fst G G)) '' pairedSet f (RightSet A u) (RightSet B v) =
      RightSet (A.map f) (f u) ∩ RightSet (B.map f) (f v) := by
  rw [paired_projection, project_coset, project_coset]

theorem paired_coset (f : G →* H) (A B : Subgroup G) (u v : G) (w : G × G)
    (hw : w ∈ pairedSet f (RightSet A u) (RightSet B v)) :
    pairedSet f (RightSet A u) (RightSet B v) = RightSet (pairedSubgroup f A B) w := by
  rw [rightSet_eq_of_mem hw.1, rightSet_eq_of_mem hw.2.1]
  ext p
  change p.1 * w.1⁻¹ ∈ A ∧ p.2 * w.2⁻¹ ∈ B ∧ f p.1 = f p.2 ↔
    (p.1 * w.1⁻¹ ∈ A ∧ p.2 * w.2⁻¹ ∈ B) ∧ f (p.1 * w.1⁻¹) = f (p.2 * w.2⁻¹)
  rw [map_mul, map_mul, map_inv, map_inv, hw.2.2, mul_left_inj, and_assoc]

theorem pairedSubgroup_projection (f : G →* H) (A B : Subgroup G) :
    (pairedSubgroup f A B).map (f.comp (MonoidHom.fst G G)) = A.map f ⊓ B.map f := by
  ext h
  constructor
  · rintro ⟨p, ⟨⟨ha, hb⟩, he⟩, rfl⟩
    exact ⟨⟨p.1, ha, rfl⟩, ⟨p.2, hb, ((mem_equalPairs _ _ _).mp he).symm⟩⟩
  · rintro ⟨⟨x, hx, rfl⟩, ⟨y, hy, he⟩⟩
    exact ⟨(x, y), ⟨⟨hx, hy⟩, he.symm⟩, rfl⟩

theorem pairedSubgroup_kernel (f : G →* H) (A B : Subgroup G) :
    pairedSubgroup f A B ⊓ (f.comp (MonoidHom.fst G G)).ker =
      (A ⊓ f.ker).prod (B ⊓ f.ker) := by
  ext p
  change ((p.1 ∈ A ∧ p.2 ∈ B) ∧ f p.1 = f p.2) ∧ f p.1 = 1 ↔
    (p.1 ∈ A ∧ f p.1 = 1) ∧ p.2 ∈ B ∧ f p.2 = 1
  exact ⟨fun h => ⟨⟨h.1.1.1, h.2⟩, h.1.1.2, h.1.2.symm.trans h.2⟩,
    fun h => ⟨⟨⟨h.1.1, h.2.1⟩, h.1.2.trans h.2.2.symm⟩, h.1.2⟩⟩

/-- Supply paired lifts of the projected intersection generators and
generators of both independent kernels. The resulting list generates
the entire paired subgroup. -/
theorem pairedSubgroup_generators (f : G →* H) (A B : Subgroup G)
    (s : List (G × G)) (a b : List G)
    (hs : ∀ p ∈ s, p ∈ pairedSubgroup f A B)
    (hproj : listGroup (s.map (f.comp (MonoidHom.fst G G))) = A.map f ⊓ B.map f)
    (ha : listGroup a = A ⊓ f.ker) (hb : listGroup b = B ⊓ f.ker) :
    listGroup (s ++ productGenerators a b) = pairedSubgroup f A B := by
  rw [listGroup_append, listGroup_product, ha, hb, ← pairedSubgroup_kernel]
  apply generated_by_image_kernel
  · exact (Subgroup.closure_le _).mpr (fun x hx => hs x hx)
  · rw [← listGroup_map, hproj, pairedSubgroup_projection]

/-- A complete diagonal answer in the second projection suffices. Pull
back within the paired coset, then project to either original coordinate. -/
theorem product_inter (f : G →* H) (g : G →* P) (hfaith : Function.Injective (f.prod g))
    (S T : Set G) (D : Set (P × P))
    (hD : D = (g.prodMap g) '' pairedSet f S T ∩ (diagonal P : Set (P × P))) :
    Prod.fst '' (pairedSet f S T ∩ (g.prodMap g) ⁻¹' D) = S ∩ T := by
  subst D
  ext x
  constructor
  · rintro ⟨p, ⟨⟨hs, ht, he⟩, _, hd⟩, rfl⟩
    have heq : p.1 = p.2 := hfaith (Prod.ext he hd)
    exact ⟨hs, heq.symm ▸ ht⟩
  · rintro ⟨hs, ht⟩
    have hp : (x, x) ∈ pairedSet f S T := ⟨hs, ht, rfl⟩
    exact ⟨(x, x), ⟨hp, ⟨(x, x), hp, rfl⟩, rfl⟩, rfl⟩

namespace RightAction

/-- Independent copies of an action on a square. Contrast with `prod`,
which uses one element on both coordinates. -/
def square (ρ : RightAction G X) : RightAction (G × G) (X × X) :=
  (ρ.comap (MonoidHom.fst G G)).prod (ρ.comap (MonoidHom.snd G G))

@[simp] theorem square_act (ρ : RightAction G X) (x : X × X) (g : G × G) :
    ρ.square.act x g = (ρ.act x.1 g.1, ρ.act x.2 g.2) := rfl

end RightAction

/-- Binary coloring used by the diagonal test. -/
def diagonalColor [DecidableEq X] (p : X × X) : Bool := decide (p.1 = p.2)

/-- Faithfulness is used only in the reverse direction of the diagonal
test. Without it, two distinct elements with the same action would pass. -/
theorem diagonal_stabilizer [DecidableEq X] (ρ : RightAction P X)
    (hfaith : Function.Injective ρ.toPerm) :
    ρ.square.colorStabilizer diagonalColor = diagonal P := by
  ext ⟨g, h⟩
  rw [RightAction.mem_colorStabilizer, mem_diagonal]
  constructor
  · intro he
    have hall : ∀ x, ρ.act x g = ρ.act x h := by
      intro x
      apply of_decide_eq_true
      exact (he (x, x)).symm.trans (by simp [diagonalColor])
    apply hfaith
    rw [← inv_inj]
    ext x
    rw [ρ.inv_toPerm_apply, ρ.inv_toPerm_apply, hall]
  · change g = h → _
    rintro rfl ⟨x, y⟩
    have hi : ρ.act x g = ρ.act y g ↔ x = y := (ρ.actEquiv g).injective.eq_iff
    simp [diagonalColor, hi]

/-- Align a right coset by its representative and test the diagonal with
one binary string question on the square of the faithful domain. -/
theorem diagonal_of_string [DecidableEq X] (ρ : RightAction P X)
    (hfaith : Function.Injective ρ.toPerm) (D : Subgroup (P × P)) (z : P × P) :
    (fun d : D => (d : P × P) * z) ''
      Matches (ρ.square.comap D.subtype)
        (stringTable (ρ.square.comap D.subtype) diagonalColor
          (fun x => diagonalColor (ρ.square.act x z))) =
      RightSet D z ∩ (diagonal P : Set (P × P)) := by
  rw [← diagonal_stabilizer ρ hfaith]
  ext g
  constructor
  · rintro ⟨d, hd, rfl⟩
    refine ⟨(mul_mem_rightSet _ _ _).mpr d.2, ?_⟩
    change (d : P × P) * z ∈ ρ.square.colorStabilizer diagonalColor
    rw [RightAction.mem_colorStabilizer]
    intro x
    rw [ρ.square.act_mul]
    exact (stringTable_iff _ _ _ _).mp hd x
  · rintro ⟨hd, hg⟩
    refine ⟨⟨g * z⁻¹, hd⟩, (stringTable_iff _ _ _ _).mpr ?_, inv_mul_cancel_right _ _⟩
    intro x
    change diagonalColor x = diagonalColor (ρ.square.act (ρ.square.act x (g * z⁻¹)) z)
    rw [← ρ.square.act_mul, inv_mul_cancel_right]
    exact hg x

end GI
