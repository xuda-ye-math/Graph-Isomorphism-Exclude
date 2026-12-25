module

public import Isomorphism.First.Enumeration.Mixed.Selection.Values

@[expose] public section

/-!
# Recovering the root position from a retained anchor
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.Selector

open Formula Image Mixed.Cover GI.Selection GI.Tables GI.Position.Equalizer
open GI.RAM.First.Quartic.LabelScheme GI.Faithful

structure Path where
  B : Board
  C : Board
  P : Type
  [eqP : DecidableEq P]
  m : ℕ
  v : P ≃ Fin m
  anchor : B.X ↪ P
  key : C.X → P
  width : B.X → ℕ
  localWidth : C.X → ℕ
  inherited : ∀ y, ∃ x, anchor x = key y ∧ width x = localWidth y

attribute [instance] Path.eqP

namespace Path

variable (p : Path) (j : Fin p.C.n)

abbrev original (x : p.B.X) := (p.v (p.anchor x)).val
abbrev retained (y : p.C.X) := (p.v (p.key y)).val

theorem matching (x : p.B.X) (y : p.C.X) :
    p.original x = p.retained y ↔ p.anchor x = p.key y := by
  rw [original,retained,Fin.val_inj,p.v.injective.eq_iff]

def source := Classical.choose (p.inherited (p.C.slot j))
def index := p.B.rank (p.source j)

theorem equal (i : Fin p.B.n) :
    p.original (p.B.slot i) = p.retained (p.C.slot j) ↔ i = p.index j := by
  have h := (Classical.choose_spec (p.inherited (p.C.slot j))).1
  rw [matching,← h,p.anchor.injective.eq_iff]
  exact p.B.rank.symm_apply_eq

theorem read : p.width (p.B.slot (p.index j)) = p.localWidth (p.C.slot j) := by
  have h : p.B.slot (p.index j) = p.source j := p.B.rank.symm_apply_apply _
  rw [h]
  exact (Classical.choose_spec (p.inherited (p.C.slot j))).2

abbrev focus := (p.C.d.points.map p.localWidth).headD 1
abbrev active := same p.localWidth p.focus

def marked : Finset p.B.X :=
  Finset.univ.filter fun x => p.anchor x ∈ p.active.image p.key

end Path

variable {α β : Type} {Γ : Context α} {Δ : Context β} {p : α → Path}

structure Known (Γ : Context α) (p : α → Path) : Prop where
  total : Num Γ (fun i => (p i).B.n)
  current : Num Γ (fun i => (p i).C.n)
  original : Values Γ (fun i => (p i).B) (fun i => (p i).original)
  retained : Values Γ (fun i => (p i).C) (fun i => (p i).retained)
  width : Values Γ (fun i => (p i).B) (fun i => (p i).width)

namespace Known

variable (h : Known Γ p)
include h

theorem pull (e : β → α) (k : Γ.Key → Δ.Key) (he : ∀ j i, Δ.val (k j) i = Γ.val j (e i)) :
    Known Δ (p ∘ e) :=
  ⟨h.total.pull e k he,h.current.pull e k he,h.original.pull e k he,
    h.retained.pull e k he,h.width.pull e k he⟩

theorem liftFin (n : α → ℕ) : Known (Γ.bindFin n) (p ∘ Sigma.fst) :=
  h.pull Sigma.fst some (fun _ _ => rfl)

theorem lookup (j : ∀ i, Fin (p i).C.n) (hj : Num Γ (fun i => (j i).val)) :
    Num Γ (fun i => ((p i).index (j i)).val) := by
  let n := fun i => (p i).B.n
  let Q := fun i (k : Fin (n i)) =>
    (p i).original ((p i).B.slot k) = (p i).retained ((p i).C.slot (j i))
  refine firstFin (p := Q) h.total (bit_eq_num h.original.all
    ((h.retained.read j hj).liftFin n)) (fun i => (p i).index (j i))
      (fun i => ((p i).equal _ _).mpr rfl) ?_
  exact fun i k lt he => lt.ne (congrArg Fin.val (((p i).equal _ _).mp he))

theorem widths : Values Γ (fun i => (p i).C) (fun i => (p i).localWidth) := by
  let n := fun i => (p i).C.n
  have t := (h.liftFin n).lookup Sigma.snd (Num.finIndex Γ n)
  exact Values.make h.current ((h.width.liftFin n).read
    (fun z => (p z.1).index z.2) t |>.congr fun z => (p z.1).read _)

theorem active : Shown Γ (fun i => (p i).C) (fun i => (p i).active) := by
  let n := fun i => (p i).C.n
  have b := h.widths
  exact Shown.make h.current ((bit_eq_num b.all ((b.focus h.current).liftFin n)).congr
    fun z => congrArg bit (propext (same_iff ..).symm))

end Known

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.Selector
