module

public import GIReduce.Bound.Height.Align.Goal
public import GIReduce.Bound.Height.Align.FiberFit

@[expose] public section

/-!
# Feeding the constrained row pairs to the second upper request

Each valid projected pair lies over the common top. Translate before
testing the fiber condition, so that the diagonal in the upper request
always means literal agreement modulo the current layer.
-/

namespace GI.Faithful.Ordinary.Frame

def translateAlong {G H : Type} [Group G] [Group H] (f : G →* H) (u : H)
    (z : GeneratorCoset G) : GeneratorCoset H :=
  ⟨z.generators.map f,f z.rep * u⟩

theorem translateAlong_exact {G H : Type} [Group G] [Group H] (f : G →* H) (u : H)
    (z : GeneratorCoset G) :
    (translateAlong f u z).solutions = (fun g => f g*u) '' z.solutions := by
  change RightSet (listGroup (z.generators.map f)) (f z.rep*u) = _
  rw [listGroup_map]
  ext g
  have he : g ∈ RightSet ((listGroup z.generators).map f) (f z.rep*u) ↔
      g*u⁻¹ ∈ RightSet ((listGroup z.generators).map f) (f z.rep) := by
    rw [mem_rightSet,mem_rightSet,mul_inv_rev,mul_assoc]
  rw [he,← project_coset]
  exact exists_congr fun x => and_congr_right' eq_mul_inv_iff_mul_eq

namespace Stage

variable {d : ℕ} {j : Internal d} {F : Frame j} {b : Bool} (s : F.Stage b)
    (w : GeneratorCoset (j.cover.group × j.cover.group))
    (z : GeneratorCoset (s.G w × s.G w))

def placeCoset := translateAlong ((s.G w).subtype.prodMap (s.G w).subtype)
  (1,(s.offset w).val.val) z

theorem placeCoset_exact (hz : z.solutions = s.goal w) :
    (s.placeCoset w z).solutions = s.limited w := by
  rw [placeCoset,translateAlong_exact,hz,← s.place_exact w]
  exact congrArg (fun f => f '' s.goal w) (funext fun p => Prod.ext (mul_one p.1.val) rfl)

theorem limited_fiber : s.limited w ⊆ F.Fiber :=
  fun p hp => (F.fiber_iff p).mpr hp.2.2.1

def pack := F.fitCoset (s.placeCoset w z)

theorem pack_length : (s.pack w z).generators.length ≤ (j.degree+j.degree)^2 :=
  F.fitCoset_length _

theorem pack_exact (hz : z.solutions = s.goal w) :
    F.Fiber.subtype '' (s.pack w z).solutions = s.limited w := by
  have he := s.placeCoset_exact w z hz
  exact (F.fitCoset_exact _ (he ▸ s.limited_fiber w)).trans he

theorem inside : s.slice.group ≤ F.kernel := s.thin.trans F.witnessSlice_le

def secondRequest := F.pairedRequest s.slice s.full s.inside (s.pack w z)

theorem second_compact : (s.secondRequest w z).Compact :=
  F.paired_compact _ _ _ _

theorem second_size : (s.secondRequest w z).measure ≤ (2*j.degree+2)^5 :=
  F.paired_size _ _ _ _

def restricted (r : (s.secondRequest w z).Reply) :=
  F.pullReply s.slice s.full s.inside (s.pack w z) r

theorem restricted_compact (r : (s.secondRequest w z).Reply) :
    Tables.Compact (j.degree+j.degree) (s.restricted w z r) :=
  F.pullReply_compact _ _ _ _ _

def selected : Set (j.cover.group × j.cover.group) :=
  {p | p ∈ s.limited w ∧ p.1*p.2⁻¹ ∈ s.slice.group}

theorem restricted_exact (hz : z.solutions = s.goal w) (r : (s.secondRequest w z).Reply)
    (hr : (s.secondRequest w z).Good r) :
    F.Fiber.subtype '' (GeneratorCoset.interpret (s.restricted w z r)).solutions =
      s.selected w := by
  rw [restricted,F.pullReply_exact _ _ _ _ _ hr]
  have he := s.pack_exact w z hz
  ext p
  constructor
  · rintro ⟨u,⟨hu,hv⟩,rfl⟩
    exact ⟨he ▸ Set.mem_image_of_mem _ hu,hv⟩
  rintro ⟨hu,hv⟩
  rw [← he] at hu
  obtain ⟨u,hu,rfl⟩ := hu
  exact ⟨u,⟨hu,hv⟩,rfl⟩

end Stage
end GI.Faithful.Ordinary.Frame
