module

public import Isomorphism.First.Enumeration.Mixed.Selection.Path

@[expose] public section

/-!
# Weighted selection using only inherited anchor ranks
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.Selector

open Formula Image Mixed.Cover GI.Selection GI.Tables GI.Position.Equalizer
open GI.RAM.First.Quartic.LabelScheme GI.Faithful

namespace Path

variable (p : Path) (x : p.B.X) (j : Fin p.C.n) (I : Finset p.B.X)

theorem mem_marked : x ∈ p.marked ↔ ∃ y : Fin p.C.n,
    p.C.slot y ∈ p.active ∧ p.original x = p.retained (p.C.slot y) := by
  simp only [marked,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_image,matching]
  constructor
  · rintro ⟨y,hy,he⟩
    refine ⟨p.C.rank y,?_⟩
    rw [show p.C.slot (p.C.rank y) = y from p.C.rank.symm_apply_apply y]
    exact ⟨hy,he.symm⟩
  exact fun ⟨_,hy,he⟩ => ⟨_,hy,he.symm⟩

theorem selected :
    p.key (p.C.slot j) ∈ I.image p.anchor ↔ p.B.slot (p.index j) ∈ I := by
  have eq := (p.matching _ _).mp ((p.equal j _).mpr rfl)
  rw [← eq]
  simp only [Finset.mem_image,p.anchor.injective.eq_iff,exists_eq_right]

def result := p.active.filter fun y => p.key y ∈ I.image p.anchor

end Path

variable {α : Type} {Γ : Context α} {p : α → Path}

namespace Known

variable (h : Known Γ p)
include h

theorem marked : Shown Γ (fun i => (p i).B) (fun i => (p i).marked) := by
  let n := fun i => (p i).B.n
  let m := fun z : Σ i, Fin (n i) => (p z.1).C.n
  have g := h.liftFin n
  have a := Shown.atSlot (g.active.liftFin m) Sigma.snd (Num.finIndex (Γ.bindFin n) m)
  have c := bit_eq_num (h.original.all.liftFin m) g.retained.all
  apply Shown.make h.total
  apply (bit_exists (Γ := Γ.bindFin n) (n := m) (q := fun z j =>
    (p z.1).C.slot j ∈ (p z.1).active ∧ (p z.1).original ((p z.1).B.slot z.2) =
      (p z.1).retained ((p z.1).C.slot j)) g.current (bit_and a c)).congr
  exact fun z => congrArg bit (propext ((p z.1).mem_marked _).symm)

theorem filter {I : ∀ i, Finset (p i).B.X}
    (v : Shown Γ (fun i => (p i).B) I) :
    Shown Γ (fun i => (p i).C) (fun i => (p i).result (I i)) := by
  let n := fun i => (p i).C.n
  have g := h.liftFin n
  have k := Num.finIndex Γ n
  have y := Shown.atSlot (v.liftFin n) (fun z => (p z.1).index z.2)
    (g.lookup Sigma.snd k)
  apply Shown.make h.current
  apply (bit_and (Shown.atSlot g.active Sigma.snd k) y).congr
  intro z
  rw [Path.result,Finset.mem_filter,Path.selected]
  rfl

end Known

structure Query extends Path where
  G : Type
  [groupG : Group G]
  ρ : RightAction G B.X
  gens : List G
  generated : listGroup gens = ⊤
  d : ℕ
  hd : 5 ≤ d
  sizes : Sizes d G

attribute [instance] Query.groupG

namespace Query

variable (q : Query)

abbrev goal := GI.Selection.target q.d q.focus

abbrev world : World where
  B := q.B
  G := q.G
  ρ := q.ρ
  gens := q.gens
  generated := q.generated
  d := q.d
  hd := q.hd
  sizes := q.sizes
  E := q.marked
  b := q.goal

def seed :=
  if q.goal ≤ q.active.card then q.result q.world.output else q.active

end Query

theorem select {q : α → Query} (h : Known Γ (fun i => (q i).toPath))
    (d : Num Γ (fun i => (q i).d)) (m : Num Γ (fun i => 2^(q i).B.n))
    (g : PermList Γ (fun i => (q i).gens.map (q i).world.perm)) :
    Shown Γ (fun i => (q i).C) (fun i => (q i).seed) := by
  have b : Num Γ (fun i => (q i).goal) :=
    maximum (Num.const Γ 1) (Atom.Prime.divide d (h.widths.focus h.current))
  have u : Input Γ (fun i => (q i).world) := ⟨m,g,h.marked,b⟩
  have a := h.active
  have yes := h.filter u.choose
  apply cases_word (leBit b (Shown.card a))
  · apply (yes.reindex Subtype.val).congr
    intro i
    change _ = (q i.val).C.code (q i.val).seed
    rw [Query.seed,ite_eq_left i.property]
    rfl
  apply (a.reindex Subtype.val).congr
  intro i
  change _ = (q i.val).C.code (q i.val).seed
  rw [Query.seed,ite_eq_right i.property]
  rfl

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.Selector
