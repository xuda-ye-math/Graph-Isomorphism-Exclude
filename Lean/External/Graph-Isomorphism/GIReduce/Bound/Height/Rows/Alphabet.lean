module

public import GIReduce.Bound.Height.Detect.Recognize
public import GITheory.Table.Fixed.Alternating.Locate
public import GITheory.Table.Fixed.Coordinates.Numbering

@[expose] public section

/-!
# Small faithful domains for transports of simple groups

In alternating degree at least nine use the natural letters,
encoded by the sets of three-cycles moving them. The marker is
certified in every alternating model. Otherwise use singleton
sets of group elements. This includes degrees seven and eight,
whose orders are bounded by an absolute constant.
-/

namespace GI.Faithful.Rows

open GI.Height GI.Height.Compute GI.Tables.Fixed GI.Tables.Fixed.Recognition
  GI.Tables.Label.Decode GI.Service

structure Alphabet (T : Type) [Group T] [DecidableEq T] where
  points : List (Finset T)
  nodup : points.Nodup
  small : letters T < 9 → ∀ p, p ∈ points ↔ ∃ t, p = {t}
  large : ∀ v, 9 ≤ v → ∀ e : T ≃* Alt v,
    ∃ z : Sample T v, z.Model e ∧ points = z.points

namespace Alphabet

variable {T X : Type} [Group T] [DecidableEq T] [Finite T]
    (s : List T) (hs : listGroup s = ⊤)

def regular (hs : listGroup s = ⊤) (m : ℕ) (hm : m = Nat.card T) (ht : letters T < 9) :
    Alphabet T where
  points := (Numbering.elements s m).map fun t => {t}
  nodup := (Numbering.distinct _ _).map (by
    intro x y he
    simpa using he)
  small _ p := by
    rw [List.mem_map]
    exact ⟨fun ⟨t,_,he⟩ => ⟨t,he.symm⟩,fun ⟨t,he⟩ =>
      ⟨t,Numbering.complete _ _ hs hm.symm t,he.symm⟩⟩
  large v hv e := by
    rw [letters_eq (by omega) e] at ht
    omega

variable [IsSimpleGroup T] [Group.IsPerfect T] [Fintype X] [DecidableEq X]
    (D : Domain T X)

def natural (hs : listGroup s = ⊤) (D : Domain T X) (v : ℕ) (hv : 9 ≤ v)
    (he : Nonempty (T ≃* Alt v)) : Alphabet T := by
  let mark := locate D s hs (d := v) ⟨v,hv,le_rfl,he⟩
  let z : Sample T v := ⟨s,hs,mark.marker,by
    obtain ⟨e⟩ := he
    exact ⟨v,hv,le_rfl,e,mark.triple v hv le_rfl e⟩⟩
  have hl : letters T = v := by
    obtain ⟨e⟩ := he
    exact letters_eq (by omega) e
  refine ⟨z.points,z.nodup,fun ht => (ht.not_ge (hl.ge.trans' hv)).elim,?_⟩
  intro w hw f
  have heq : w = v := (letters_eq (by omega) f).symm.trans hl
  subst w
  exact ⟨z,⟨hv,le_rfl,mark.triple v hv le_rfl f⟩,rfl⟩

def compute (hs : listGroup s = ⊤) (D : Domain T X) : Alphabet T :=
  match h : Detect.recognize D s hs with
  | none => regular s hs (D.order s) (order_eq _ _ hs) ((Detect.recognize_none D s hs).mp h)
  | some v => natural s hs D v ((Detect.recognize_iff D s hs).mp h).1
      ((Detect.recognize_iff D s hs).mp h).2

end Alphabet
end GI.Faithful.Rows
