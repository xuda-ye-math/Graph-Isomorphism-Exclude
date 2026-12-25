module

public import GIReduce.Bound.Ordinary.Enlarge.Kernel

@[expose] public section

/-!
# Numbering nonempty rows and one top slot

The original projection can have arbitrarily many empty row labels.
Only occupied rows and one dummy slot for the top are needed. Thus the
count bound holds without imposing an extra condition on the input.
-/

namespace GI.Faithful.Linked.Presented

variable {G Q : Type} [Group G] [Group Q] {d m s k n : ℕ} (x : Presented d m s k n G Q)

def active := Finset.univ.image x.P.owner

theorem active_iff (i : Fin k) : i ∈ x.active ↔ ∃ t, x.P.owner t = i := by
  simp [active]

theorem active_size : x.active.card ≤ n :=
  Finset.card_image_le.trans (by rw [Finset.card_univ,Fintype.card_fin])

def position (t : Fin n) : x.active :=
  ⟨x.P.owner t,(x.active_iff _).mpr ⟨t,rfl⟩⟩

theorem active_perm (q : Q) (i : Fin k) : x.P.rows q i ∈ x.active ↔ i ∈ x.active := by
  obtain ⟨g,rfl⟩ := x.P.onto q
  rw [x.active_iff,x.active_iff]
  constructor
  · rintro ⟨y,hy⟩
    obtain ⟨t,rfl⟩ := (x.P.points g).surjective y
    exact ⟨t,(x.P.rows _).injective ((x.P.moves _ _).symm.trans hy)⟩
  rintro ⟨t,rfl⟩
  exact ⟨_,x.P.moves _ _⟩

def rowAction : Q →* Equiv.Perm x.active where
  toFun q := (x.P.rows q).subtypePerm (x.active_perm q)
  map_one' := by
    refine Equiv.ext (fun i => Subtype.ext ?_)
    exact congrArg (fun p : Equiv.Perm _ => p i.val) x.P.rows.map_one
  map_mul' q r := by
    refine Equiv.ext (fun i => Subtype.ext ?_)
    exact congrArg (fun p : Equiv.Perm _ => p i.val) (x.P.rows.map_mul q r)

abbrev Slots := ↥x.active ⊕ Fin 1

def numbering : x.Slots ≃ Fin (x.active.card+1) :=
  ((x.active.orderIsoOfFin rfl).toEquiv.symm.sumCongr (Equiv.refl _)).trans finSumFinEquiv

def slotAction : Q →* Equiv.Perm x.Slots :=
  (Equiv.Perm.sumCongrHom _ _).comp (x.rowAction.prod 1)

def slots : x.Carrier →* Perm (x.active.card+1) :=
  x.numbering.permCongrHom.toMonoidHom.comp (x.slotAction.comp x.readTop)

theorem slots_trivial : x.readTop.ker ≤ x.slots.ker := by
  intro g hg
  change x.numbering.permCongrHom (x.slotAction (x.readTop g)) = 1
  rw [show x.readTop g = 1 from hg,map_one,map_one]

theorem slots_apply (g : x.Carrier) (i : x.Slots) :
    x.slots g (x.numbering i) = x.numbering (x.slotAction (x.readTop g) i) :=
  congrArg (x.numbering ∘ x.slotAction (x.readTop g)) (x.numbering.symm_apply_apply i)

theorem slots_symm (g : x.Carrier) (i : Fin (x.active.card+1)) :
    x.numbering.symm (x.slots g i) = x.slotAction (x.readTop g) (x.numbering.symm i) := by
  apply x.numbering.injective
  rw [x.numbering.apply_symm_apply,← x.slots_apply,x.numbering.apply_symm_apply]

def owner : Fin (s+n) → Fin (x.active.card+1) :=
  x.numbering ∘ Sum.elim (fun _ => .inr 0) (Sum.inl ∘ x.position) ∘ finSumFinEquiv.symm

theorem owner_top (y : Fin s) : x.owner (finSumFinEquiv (.inl y)) = x.numbering (.inr 0) := by
  simp only [owner,Function.comp_apply,Equiv.symm_apply_apply,Sum.elim_inl]

theorem owner_point (t : Fin n) :
    x.owner (finSumFinEquiv (.inr t)) = x.numbering (.inl (x.position t)) := by
  simp only [owner,Function.comp_apply,Equiv.symm_apply_apply,Sum.elim_inr]

theorem action_eval (g : x.Carrier) (y : Fin s ⊕ Fin n) :
    g.val (finSumFinEquiv y) = finSumFinEquiv (Sum.map (x.topAction g)
      (x.P.value (x.enlargement.equiv.symm g)) y) := by
  have he : x.permutation (x.enlargement.equiv.symm g) = g.val :=
    congrArg Subtype.val (x.enlargement.equiv.apply_symm_apply g)
  rw [← he]
  change (finSumFinEquiv.permCongr (Equiv.sumCongr (x.topAction g)
    (x.P.value (x.enlargement.equiv.symm g)))) (finSumFinEquiv y) = _
  rw [Equiv.permCongr_apply,Equiv.symm_apply_apply]
  cases y <;> rfl

theorem moves (g : x.Carrier) (y : Fin (s+n)) :
    x.owner (g.val y) = x.slots g (x.owner y) := by
  obtain ⟨u,rfl⟩ := (finSumFinEquiv (m := s) (n := n)).surjective y
  rw [x.action_eval]
  cases u with
  | inl y =>
    rw [Sum.map_inl,x.owner_top,x.owner_top,x.slots_apply]
    rfl
  | inr t =>
    rw [Sum.map_inr,x.owner_point,x.owner_point,x.slots_apply]
    exact congrArg (x.numbering ∘ Sum.inl)
      (Subtype.ext (x.P.value_moves (x.enlargement.equiv.symm g) t))

end GI.Faithful.Linked.Presented
