module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Select.Recode

@[expose] public section

/-!
# The two parts of a non-solvable update

The terminal derived subgroup is normal, perfect, and in this branch
nontrivial. The flag search supplies two generator lists inside it.
The assembly phase makes all conjugate corrections simultaneously
and returns a list in the current group.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.SelectionRAM

open Formula Image GI.Faithful GI.Position GI.Position.Batches GI.Position.Equalizer
open GI.RAM.ShortRead GI.RAM.First.Affine.Chart
open EqualizerRAM

namespace Pass

variable (x : Pass)

abbrev ι := x.H.subtype.comp x.J.subtype
abbrev jact := x.u.comp x.J.subtype
abbrev η := x.ρ.comap x.J.subtype

theorem injective_j : Function.Injective x.jact :=
  x.injective.comp x.J.subtype_injective

theorem faithful_j : Function.Injective x.η.toPerm :=
  restricted_faithful _ _ x.faithful

theorem bound : Nat.card x.H ≤ 2^x.a.fuel := by
  simpa only [Nat.card_eq_fintype_card (α := x.a.P)] using card_le_degree_pow x.ρ x.faithful

theorem terminal_eq : x.J = Subgroup.derivedSeries x.H x.a.fuel :=
  NormalList.derived_correct _ _ _ x.faithful x.a.R.complete (internal_generated _) _

instance normal : x.J.Normal :=
  x.terminal_eq.symm ▸ Subgroup.derivedSeries_normal x.H x.a.fuel

instance perfect : Group.IsPerfect x.J := by
  rw [Subgroup.isPerfect_iff,x.terminal_eq,← Subgroup.derivedSeries_succ,
    derivedSeries_stable x.bound _ (Nat.le_succ x.a.fuel)]

theorem nontrivial (hn : ¬ x.soluble) : Nontrivial x.J :=
  (Subgroup.nontrivial_iff_ne_bot _).mpr fun hb => hn
    ((x.a.R.isSolvable_iff x.s).mpr ((isSolvable_iff_at_bound x.bound).mpr
      (x.terminal_eq.symm.trans hb)))

abbrev Supply := Selection.Supplied x.J x.a.cap

def search (hn : ¬ x.soluble) : x.Supply :=
  let _ := x.nontrivial hn
  Selection.flagSearch x.a.w x.ι (internal x.js) (internal_generated _) x.a.d.points
    x.a.d.full x.a.faithful (x.H.subtype_injective.comp x.J.subtype_injective)
    x.η x.a.R.points x.faithful_j x.a.R.complete
    (by rw [Nat.card_eq_fintype_card];exact le_max_left _ _)
    (fun y => (x.a.local_bound y).trans (le_max_right _ _))

abbrev update (D : x.Supply) :=
  D.assemble x.ρ x.a.R.points x.faithful x.a.R.complete (internal x.s)
    (internal_generated _) (internal x.js) (internal_generated _)

theorem result (hn : ¬ x.soluble) :
    (x.next hn).map x.a.u = (x.update (x.search hn)).gens.map x.u := by
  rw [next,Domain.next,List.map_map]
  rfl

end Pass

variable {α β : Type} {Γ : Formula.Context α} {x : α → Pass}

theorem Known.internal_terminal (h : Known Γ x) :
    PermList Γ (fun i => (internal (x i).js).map (x i).jact) :=
  Word.congr h.terminal (fun i => congrArg (Codec.permutation _).list.put
    (internal_numbered (x i).u (x i).js).symm)

structure Supplied (Γ : Formula.Context α) (x : α → Pass)
    (D : ∀ i, (x i).Supply) : Prop where
  known : Known Γ x
  lower : PermList Γ (fun i => (D i).ks.map (x i).jact)
  upper : PermList Γ (fun i => (D i).vs.map (x i).jact)

def Searches : Prop :=
  ∀ {α : Type} {Γ : Formula.Context α} (x : α → Pass) (hn : ∀ i, ¬ (x i).soluble),
    Known Γ x → Supplied Γ x (fun i => (x i).search (hn i))

def Assembles : Prop :=
  ∀ {α : Type} {Γ : Formula.Context α} (x : α → Pass) (D : ∀ i, (x i).Supply),
    Supplied Γ x D → PermList Γ (fun i => ((x i).update (D i)).gens.map (x i).u)

theorem advances_of_parts (find : Searches) (assemble : Assembles) : Advances := by
  intro α Γ x hn h
  exact Word.congr (assemble x _ (find x hn h)) fun i =>
    congrArg (Codec.permutation _).list.put ((x i).result (hn i)).symm

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.SelectionRAM

