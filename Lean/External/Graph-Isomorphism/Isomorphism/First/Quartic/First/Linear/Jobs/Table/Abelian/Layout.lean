module

public import Isomorphism.First.Quartic.First.Linear.Jobs.Table.Abelian.Ground

@[expose] public section

/-!
# A restriction in the original group of the table

The radical marking is made on the descended action. Its parent
map and mask are unchanged by pullback. To expose an area bound
without a size invariant on intermediate grids, enlarge the upper
estimate by the actual row count.
-/

noncomputable section

namespace GI.Quartic.TableRAM.Primitive.Abelian

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.ShortRead
open GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.Faithful GI.Tables GI.Tables.Fixed GI.Tables.Fixed.Radical
open Labelled.Subsets (Place Permit RunsAt)

variable {r : Rates} {a : ℕ}

theorem charged (z : Place) (q : z.Cmd) (n : ℕ) :
    z.log (.charge n q) = z.log q ∧ z.out (.charge n q) = z.out q :=
  ⟨rfl,rfl⟩

namespace Point

variable (b : Point r a)

abbrev width := localWidth b.n (narrow b.z.y.d a)
abbrev limit := (areaCap a).eval (Scales.mk b.z.y.d).P (b.z.y.x.N + b.n)

theorem area : Label.allowance b.M.m b.width ≤ b.limit :=
  b.z.y.z.area_le b.z.y.hd b.row.τ b.row.hb b.p b.z.y.F b.z.y.abelian
    (Nat.le_add_right _ _) ((Nat.le_add_left _ _).trans (Nat.le_self_pow (by decide) _))

def problem : Labelled.Problem where
  x := b.z.x
  hd := b.z.place.hd
  H := b.z.H
  S := b.z.S
  n := b.M.n
  m := b.M.m
  k := b.n
  u := b.width
  ρ := b.M.points.comap b.z.D.project
  σ := b.M.parents.comap b.z.D.project
  τ := b.τ
  P := b.M.layer.comap b.z.D.project
  i := b.p
  A := b.M.active
  z := b.w
  c := b.c
  B := b.limit
  area := b.area
  small := b.small

theorem mode : b.problem.mode = 3 := rfl
theorem width_eq : b.problem.width = b.width := rfl
theorem work : b.command = Query.charge
    (b.z.t.measure b.z.R ^ (18 + b.z.rate.operation) +
      b.z.y.z.price b.z.y.hd b.row.τ b.row.hb b.p b.z.rate (b.z.t.measure b.z.R))
    b.problem.worker := rfl

theorem requests : b.z.place.log b.command = b.z.place.log b.problem.worker := by
  rw [work]
  exact (charged b.z.place b.problem.worker _).1

theorem response : b.z.place.out b.command = b.problem.reply := by
  rw [work]
  exact (charged b.z.place b.problem.worker _).2

end Point

variable {α β : Type} {Γ : Context α} {b : α → Point r a}

structure FixedRow (Γ : Context α) (b : α → Point r a) : Prop
    extends Seen Γ (fun i => (b i).toBoard) where
  start : Num Γ (fun i => (b i).p.val)

namespace FixedRow

variable (h : FixedRow Γ b)
include h

theorem weaken {Δ : Context β} {e : β → α} (inc : Inclusion Γ Δ e) :
    FixedRow Δ (b ∘ e) :=
  ⟨h.toSeen.weaken inc,h.start.pull e inc.port inc.value⟩

theorem rows : Rows Γ (fun i => (b i).row) := by
  let y := fun i => (b i).z.y.x
  let s := fun i => (b i).z.raw
  let ρ := fun i => (b i).row.τ.toPerm
  have hs : PermList Γ (fun i => (s i).map (ρ i)) :=
    Word.congr h.action (fun i => congrArg (Codec.permutation _).list.put (b i).actions.symm)
  exact ⟨h.toGiven,h.n,h.start,
    Atom.Lift.transfer (fun i => (y i).P.subtype) ρ (fun i => (y i).P.subtype_injective)
      s (fun i => (y i).gens) (fun i => (b i).z.generated) h.data.size h.n h.raw hs h.data.ambient⟩

theorem bound : Num Γ (fun i => (b i).limit) :=
  (Cap.fixed_power h.data.scale (areaCap a).param).mul
    (Cap.fixed_power (h.data.measure.add h.n) (areaCap a).size)

theorem width : Num Γ (fun i => (b i).width) :=
  Atom.General.max_num (Cap.log_num (Cap.fixed_power h.data.scale (Simple.sparseExponent a 0 + 1)))
    ((Num.const Γ 20).mul ((Num.const Γ 1).add (Cap.log_num h.n)))

end FixedRow


end GI.Quartic.TableRAM.Primitive.Abelian

