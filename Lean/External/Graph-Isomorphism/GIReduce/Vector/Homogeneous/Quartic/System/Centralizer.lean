module

public import GIReduce.Vector.Homogeneous.SingleExponential.Atoms.Marker
public import GITheory.Group.Services.Search.Domain
public import GITheory.Group.Maps.Actions
public import GIReduce.Bound.LogSquared.CoreSearch.Orbit

@[expose] public section

/-!
# The centralizer of a perfect atom section

First replace the atom by the selected element in its simple component.
The kernel of the action on the selected conjugacy orbit centralizes the
same normal closure. Sifting uses the original faithful domain and the
orbit together. Any sufficient cap gives the same ordered generators.
-/

namespace GI.Vector.Homogeneous.Split.Atoms

open GI.Service GI.Tables.Fixed Subgroup

variable {G H X : Type} [Group G] [Group H] {d : ℕ}
    (D : Domain H X) (π : H →* G) (hπ : Function.Surjective π)

abbrev Orbit (x : G) := OrbitTest.Point (conjugation π) x

abbrev action (x : G) := OrbitTest.action (conjugation π) x

def point (x : G) (g : H) : Orbit π x := Quotient.mk _ g

theorem point_fixed (x : G) (g h : H) :
    (action π x).act (point π x g) h = point π x g ↔
      (conjugation π).act x g * π h = π h * (conjugation π).act x g := by
  change point π x (g*h) = point π x g ↔ _
  rw [point,point,Quotient.eq]
  change (conjugation π).act x (g*h) = (conjugation π).act x g ↔ _
  rw [RightAction.act_mul]
  let y := (conjugation π).act x g
  change (π h)⁻¹ * y * (π h)⁻¹⁻¹ = y ↔ y * π h = π h * y
  rw [inv_inv,mul_assoc,inv_mul_eq_iff_eq_mul]

include hπ in
theorem kernel (x : G) :
    (action π x).toPerm.ker = (centralizer (hull x : Set G)).comap π := by
  ext h
  rw [RightAction.ker_iff_fixed,mem_comap,hull,normalClosure,centralizer_closure,
    mem_centralizer_iff]
  constructor
  · intro hf y hy
    obtain ⟨z,hz,hc⟩ := Group.mem_conjugatesOfSet_iff.mp hy
    obtain rfl := Set.mem_singleton_iff.mp hz
    obtain ⟨k,rfl⟩ := isConj_iff.mp hc
    obtain ⟨g,hg⟩ := hπ k⁻¹
    have he := (point_fixed π z g h).mp (hf _)
    change (π g)⁻¹ * z * (π g)⁻¹⁻¹ * π h = π h * ((π g)⁻¹ * z * (π g)⁻¹⁻¹) at he
    rwa [hg,inv_inv] at he
  intro hc y
  induction y using Quotient.inductionOn with
  | _ g =>
    apply (point_fixed π x g h).mpr
    exact hc _ (Group.mem_conjugatesOfSet_iff.mpr
      ⟨x,rfl,isConj_iff.mpr ⟨(π g)⁻¹,rfl⟩⟩)

variable [Fintype X] [DecidableEq X] [DecidableEq H]
    (s : List H) (hs : listGroup s = ⊤) (t : List H) (ht : listGroup t = π.ker)
    (a : H) (ha : SimpleAt (π a)) (hp : Group.IsPerfect (hull (π a)))
    (hg : GammaHat d (hull (π a)))

def test (g h : H) :
    Decidable ((conjugation π).act (π a) g = (conjugation π).act (π a) h) := by
  let c (z : H) := z⁻¹ * a * z
  have he (z : H) : π (c z) = (conjugation π).act (π a) z := by
    change π (z⁻¹ * a * z) = (π z)⁻¹ * π a * (π z)⁻¹⁻¹
    rw [map_mul,map_mul,map_inv,inv_inv]
  exact decidable_of_iff (D.member t (c g * (c h)⁻¹) = true) ((D.member_iff _ _).trans (by
    rw [ht,MonoidHom.mem_ker,map_mul,map_inv,mul_inv_eq_one,he,he]))

@[instance_reducible] def equality : DecidableEq (Orbit π (π a)) :=
  OrbitTest.equality _ _ (test D π t ht a)

def budget (d m : ℕ) := m^2 * d.factorial

/-- Retain the old fuel as a safety limit, stopping on the first stable list. -/
def reps (d : ℕ) :=
  (GI.LogSquared.Wide.CoreSearch.orbit (conjugation π) (π a) (test D π t ht a) s
    (budget d (Fintype.card X))).reps

theorem reps_eq (d : ℕ) :
    reps D π s t ht a d = OrbitTest.reps (conjugation π) (π a) (test D π t ht a) s
      (budget d (Fintype.card X)) :=
  GI.LogSquared.Wide.CoreSearch.orbit_order _ _ _ _ _

def points (d : ℕ) := (reps D π s t ht a d).map (point π (π a))

include hπ ha hp hg in
theorem complete :
    (reps D π s t ht a d).length ≤ budget d (Fintype.card X) ∧
      ∀ g ∈ listGroup s, ∃ r ∈ reps D π s t ht a d,
        (conjugation π).act (π a) r = (conjugation π).act (π a) g := by
  have : Finite H := Finite.of_injective _ D.faithful
  have : Finite G := Finite.of_surjective _ hπ
  let Y := Set.range ((conjugation π).act (π a))
  have hcard := (Nat.card_le_card_of_surjective π hπ).trans
    (card_le_degree_pow D.ρ D.faithful)
  rw [Nat.card_eq_fintype_card (α := X),← Nat.pow_two] at hcard
  have hb : Nat.card Y ≤ budget d (Fintype.card X) :=
    (orbit_bound hp hg ha π).trans (Nat.mul_le_mul_right _
      ((Nat.log_mono_right hcard).trans (Nat.log_pow (by decide) _).le))
  have hs' := OrbitTest.complete (conjugation π) (π a) (test D π t ht a) s _
    (fun y : Y => y.val) hb (fun y => y.property.imp fun _ e => e.symm)
    (fun g => ⟨⟨_,g,rfl⟩,rfl⟩)
  rw [reps_eq]
  exact ⟨hs'.1.trans hb,hs'.2⟩

include hπ hs ha hp hg in
theorem covers (x : Orbit π (π a)) : x ∈ points D π s t ht a d := by
  induction x using Quotient.inductionOn with
  | _ g =>
    obtain ⟨r,hr,he⟩ := (complete D π hπ s t ht a ha hp hg).2 g (hs.symm ▸ mem_top g)
    exact List.mem_map.mpr ⟨r,hr,Quotient.sound he⟩

def siftOrbit (l : List H) : List H :=
  let _ := equality D π t ht a
  let _ := Fintype.ofList _ (covers D π hπ s hs t ht a ha hp hg)
  D.reduce (D.ρ.kernelList (action π (π a)) D.points (points D π s t ht a d) l)

theorem siftOrbit_eq (l : List H) :
    listGroup (siftOrbit D π hπ s hs t ht a ha hp hg l) =
      listGroup l ⊓ (centralizer (hull (π a) : Set G)).comap π := by
  let _ := equality D π t ht a
  let _ := Fintype.ofList _ (covers D π hπ s hs t ht a ha hp hg)
  rw [siftOrbit,D.reduce_eq,← kernel π hπ]
  exact D.ρ.kernelList_correct _ _ _ l (covers D π hπ s hs t ht a ha hp hg)
    (D.ρ.sum_base_of_faithful _ _ _ D.covers D.faithful _)

def centralize (l : List H) : List H :=
  let u : Slice H G X := ⟨D,π,hπ,s,hs,t,ht,a⟩
  siftOrbit D π hπ s hs t ht (u.marked ha hp) (u.valid ha hp).1
    (u.marked_perfect ha hp) (u.marked_bounded ha hp hg) l

theorem centralize_eq (l : List H) :
    listGroup (centralize D π hπ s hs t ht a ha hp hg l) =
      listGroup l ⊓ (centralizer (hull (π a) : Set G)).comap π := by
  let u : Slice H G X := ⟨D,π,hπ,s,hs,t,ht,a⟩
  refine (siftOrbit_eq D π hπ s hs t ht (u.marked ha hp) (u.valid ha hp).1
    (u.marked_perfect ha hp) (u.marked_bounded ha hp hg) l).trans ?_
  rw [(u.valid ha hp).2]

theorem centralize_bound (l : List H) :
    (centralize D π hπ s hs t ht a ha hp hg l).length ≤ (Fintype.card X)^2 :=
  D.reduce_bound _

end GI.Vector.Homogeneous.Split.Atoms
