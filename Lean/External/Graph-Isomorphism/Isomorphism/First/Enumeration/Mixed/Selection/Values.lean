module

public import Isomorphism.First.Enumeration.Mixed.Selection.Choose
public import GIMachine.First.Atom.Prime.Arithmetic

@[expose] public section

/-!
# Integer observations indexed by the supplied position order
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.Selector

open Formula Image Mixed.Cover GI.Selection GI.Tables GI.Position.Equalizer
open GI.RAM.First.Quartic.LabelScheme GI.Faithful

variable {α β : Type} {Γ : Context α} {Δ : Context β}
    {A : α → Board} {f : ∀ i, (A i).X → ℕ}

def Values (Γ : Context α) (A : α → Board) (f : ∀ i, (A i).X → ℕ) : Prop :=
  Word Γ (fun i => (Codec.nat.vector (A i).n).put (f i ∘ (A i).slot))

namespace Values

theorem make (hn : Num Γ (fun i => (A i).n))
    (h : Num (Γ.bindFin (fun i => (A i).n)) (fun z => f z.1 ((A z.1).slot z.2))) :
    Values Γ A f := Word.vector (f := fun i => f i ∘ (A i).slot) hn h

variable (h : Values Γ A f)
include h

theorem pull (e : β → α) (k : Γ.Key → Δ.Key) (he : ∀ j i, Δ.val (k j) i = Γ.val j (e i)) :
    Values Δ (A ∘ e) (fun i => f (e i)) :=
  Word.pull h e k he

theorem liftFin (n : α → ℕ) : Values (Γ.bindFin n) (A ∘ Sigma.fst) (fun z => f z.1) :=
  h.pull Sigma.fst some (fun _ _ => rfl)

theorem read (j : ∀ i, Fin (A i).n) (hj : Num Γ (fun i => (j i).val)) :
    Num Γ (fun i => f i ((A i).slot (j i))) :=
  (Word.field h (hj.add (Num.const Γ 1))).congr fun _ => field_vector _ _

theorem all : Num (Γ.bindFin (fun i => (A i).n)) (fun z => f z.1 ((A z.1).slot z.2)) :=
  (h.liftFin (fun i => (A i).n)).read Sigma.snd (Num.finIndex Γ _)

omit h in
private theorem head {B : Board} (p : B.X → ℕ) (hn : 0 < B.n) :
    p (B.slot ⟨0,hn⟩) = (B.d.points.map p).headD 1 := by
  rw [← Ordered.listing B.d]
  have l : 0 < (List.finRange B.n).length := by rw [List.length_finRange]; exact hn
  have l' : 0 < ((List.finRange B.n).map B.slot |>.map p).length := by
    rw [List.length_map,List.length_map]
    exact l
  have eq {X : Type} (xs : List X) (x : X) (h : 0 < xs.length) :
      xs.headD x = xs[0] := by cases xs <;> first | rfl | contradiction
  rw [eq _ 1 l',List.getElem_map,List.getElem_map,List.getElem_finRange]
  rfl

theorem focus (hn : Num Γ (fun i => (A i).n)) :
    Num Γ (fun i => ((A i).d.points.map (f i)).headD 1) := by
  let P := fun i => 0 < (A i).n
  apply cases_word (leBit (Num.const Γ 1) hn)
  · let e := @Subtype.val α P
    have r := (h.pull (Δ := Γ.reindex e) e id (fun _ _ => rfl)).read
      (fun z => ⟨0,z.property⟩) (Num.const _ 0)
    exact (r.congr fun z => head (f z.val) z.property).ones
  apply (Num.const _ 1).ones.congr
  intro z
  have hl : (A z.val).d.points.length = 0 :=
    (Ordered.length _).trans (Nat.eq_zero_of_not_pos z.property)
  change _ = ones (((A z.val).d.points.map (f z.val)).headD 1)
  rw [List.length_eq_zero_iff.mp hl]
  rfl

end Values

theorem maximum {p q : α → ℕ} (h : Num Γ p) (k : Num Γ q) :
    Num Γ (fun i => max (p i) (q i)) :=
  (h.iteLe k k h).congr fun i => by
    split
    · exact (max_eq_right ‹_›).symm
    exact (max_eq_left (Nat.le_of_not_ge ‹_›)).symm

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.Selector
