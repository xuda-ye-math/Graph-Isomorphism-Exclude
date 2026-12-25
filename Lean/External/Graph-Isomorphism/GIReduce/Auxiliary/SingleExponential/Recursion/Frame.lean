module

public import GIReduce.Auxiliary.SingleExponential.Recursion.Input
public import GITheory.Auxiliary.SingleExponential.Recursion.Measure

@[expose] public section

/-!
# Frames for exact comparisons

All subgroup changes use the original coordinates. Supplied cuts retain
the same forest and spend no index. A frame also carries a short
generating list and the actual representative of its right translate.
-/

namespace GI.Auxiliary.SingleExponential.Recursion

open Normalization GI.FiniteAlgebra.Transport GI.Position.BudgetTest

structure History (C : ℕ) where
  State : Instance → Type
  valid : ∀ q, Subgroup q.G → State q → Prop
  start : ∀ q, State q
  init : ∀ q, valid q ⊤ (start q)
  bank : ∀ q, Subgroup q.G → State q → ℕ
  bound : ∀ q K t, valid q K t → bank q K t ≤ C * q.degree
  cut : ∀ q {K L} t, valid q K t → L ≤ K →
    valid q L t ∧ bank q L t ≤ bank q K t

variable {C : ℕ} (B : History C)

structure Frame (q : Instance) where
  K : Subgroup q.G
  l : List q.G
  top : listGroup l = K
  short : 2 ^ l.length ≤ Nat.card q.G
  z : q.G
  forest : B.State q
  valid : B.valid q K forest

namespace Frame

variable {B} {q : Instance} (x : Frame B q)

def make (K : Subgroup q.G) (l : List q.G) (h : listGroup l = K)
    (z : q.G) (t : B.State q) (hv : B.valid q K t) : Frame B q :=
  let : Finite q.G := q.D.finite
  ⟨K, compressWith q.D.test l, (listGroup_compressWith q.D.correct l).trans h,
    (compressWith_order q.D.correct l).trans (Subgroup.card_le_card_group _), z, t, hv⟩

def initial (B : History C) (q : Instance) (l : List q.G) (h : listGroup l = ⊤) :
    Frame B q := make ⊤ l h 1 (B.start q) (B.init q)

def localList : List x.K :=
  x.l.attach.map fun g =>
    ⟨g.val, x.top ▸ (show g.val ∈ listGroup x.l from Subgroup.subset_closure g.property)⟩

theorem local_map : x.localList.map x.K.subtype = x.l := by
  rw [localList, List.map_map]
  exact (List.attach_map_val (l := x.l) (f := id)).trans (List.map_id _)

theorem local_top : listGroup x.localList = ⊤ := by
  apply Subgroup.map_injective x.K.subtype_injective
  rw [← listGroup_map, x.local_map, x.top, Subgroup.map_top, Subgroup.subtype_range]

noncomputable def size : Size C :=
  let : Finite q.G := q.D.finite
  Size.ofGroup q.π q.D.inj x.K q.M (B.bank q x.K x.forest) q.hM
    (B.bound q x.K x.forest x.valid)

abbrev solutions := q.target x.K x.z
abbrev Answer := Output x.solutions
abbrev Restriction := q.Restriction x.K x.z

def cut (l : List q.G) (z : q.G) (h : listGroup l ≤ x.K) : Frame B q :=
  make _ l rfl z x.forest (B.cut q _ x.valid h).1

theorem cut_size (l : List q.G) (z : q.G) (h : listGroup l ≤ x.K) :
    x.size.Inherited (x.cut l z h).size := by
  have : Finite q.G := q.D.finite
  exact ⟨rfl,Size.mass_le h,(B.cut q _ x.valid h).2⟩

theorem cut_cost (c : ℕ) (l : List q.G) (z : q.G) (h : listGroup l < x.K) :
    4 * (x.cut l z h.le).size.weight c ≤ x.size.weight c := by
  have : Finite q.G := q.D.finite
  exact x.size.continuation c _ (x.cut_size l z h.le) le_rfl (Size.mass_lt h)

theorem cut_target (l : List q.G) (z : q.G) (h : listGroup l ≤ x.K)
    (hz : z ∈ RightSet x.K x.z) (hs : x.solutions ⊆ RightSet (listGroup l) z) :
    (x.cut l z h).solutions = x.solutions := Instance.keep h hz hs

def merge (ys : List (Frame B q))
    (get : ∀ y : {y // y ∈ ys}, y.val.Answer)
    (cover : (⋃ y ∈ ys, y.solutions) = x.solutions) : x.Answer := by
  let : Finite q.G := q.D.finite
  let replies := ys.attach.map fun y => (get y).answer
  have he : (⋃ a ∈ replies, (GeneratorCoset.interpret a).solutions) = x.solutions := by
    rw [← cover]
    ext g
    simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨a,ha,hg⟩
      obtain ⟨y,_,rfl⟩ := List.mem_map.mp ha
      exact ⟨y.val,y.property,(get y).exact ▸
        (show g ∈ answers (get y).answer from hg)⟩
    · rintro ⟨y,hy,hg⟩
      let i : {y // y ∈ ys} := ⟨y,hy⟩
      exact ⟨(get i).answer,List.mem_map_of_mem (List.mem_attach _ _),
        (show g ∈ answers (get i).answer from (get i).exact.symm ▸ hg)⟩
  refine ⟨shorten q.D.test (GeneratorCoset.merge replies),?_,
    shorten_limit q.D.test q.D.correct _⟩
  rw [shorten_exact _ q.D.correct]
  exact (GeneratorCoset.merge_correct replies (he.symm ▸ q.closed x.K x.z)).trans he

end Frame

end GI.Auxiliary.SingleExponential.Recursion
