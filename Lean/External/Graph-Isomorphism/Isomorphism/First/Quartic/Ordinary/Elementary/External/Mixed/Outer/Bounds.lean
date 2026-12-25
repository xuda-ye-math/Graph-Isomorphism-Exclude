module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Outer.Stepper
public import GIReduce.Algebra.Finite.Cost.Assembly.Merge
public import GIMachine.First.Atom.Probe.Orbit

@[expose] public section

/-!
# Generator and word bounds for both iterations

Every nonempty intersection returns a short generator list. A split
retains the translated representative of every successful intersection
and all its generators. Empty domains instead return the input list.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.Outer

open GI.FiniteAlgebra.Transport GI.Position.Batches.Coupling GI.Tables.Subset

open Formula Image Mixed.Cover
open GI.RAM.First.Quartic.Inflation.Affine.Mixed.Replay (receipts wrap)
open GI.RAM.ShortRead GI.Position.Batches
open Mixed.Local (Task)
open GI.FiniteAlgebra.Dispatch.Cost.Assembly

abbrev compressed (t : Task) := t.width * t.width
abbrev ceiling (t : Task) :=
  t.N.R.actual.length + compressed t + 2^(board t).n * (compressed t + 1)

def limit (t : Task) := Atom.Probe.space t.width (ceiling t) + (t.width + 1)^2 + 1

variable (t : Task)

theorem certified {r : Cell t} (h : GI.Position.BudgetTest.Short r) :
    Sized (compressed t) r := by
  have hf : Function.Injective (RightAction.ofPerm t.act).toPerm := by
    rw [RightAction.toPerm_ofPerm]
    exact EqualizerRAM.actual_faithful t.N.R t.S.v
  have bound := card_le_degree_pow _ hf
  rw [Nat.card_eq_fintype_card (α := Fin (Fintype.card t.N.X + t.S.b)),Fintype.card_fin] at bound
  intro z hz
  exact (pow_le_pow_iff_right₀ (by decide : 1 < (2 : ℕ))).mp ((h z hz).trans bound)

theorem length {r : Cell t} (h : Sized (ceiling t) r) :
    (Pullback.reply t.act r).length ≤ limit t := by
  cases r with
  | none => exact Nat.succ_le_succ (Nat.zero_le _)
  | some z =>
    change ((GI.Faithful.Payload.cosetCodec t.width).put (z.project t.act)).length + 1 ≤ _
    apply Nat.succ_le_succ
    change (((Codec.permutation t.width).list.put (z.generators.map t.act)) ++
      (Codec.permutation t.width).put (t.act z.rep)).length ≤ _
    rw [List.length_append]
    exact Nat.add_le_add (Atom.Probe.list_size _ (by rw [List.length_map]; exact h z rfl))
      (GI.Tables.Size.permutation le_rfl _)

theorem alternatives_size (r : Matrix t) (I J : Axis (board t)) :
    Sized (2^(board t).n * (compressed t + 1)) (alternatives t r I J) := by
  apply merged_size
  · rw [List.length_map]
    exact ((board t).d.targets_length J _).trans
      (Nat.pow_le_pow_right (by decide) (Finset.card_le_univ J))
  intro z hz
  obtain ⟨Q,_,rfl⟩ := List.mem_map.mp hz
  exact certified t (meet_short _ _ _)

theorem stage_size (c : Matrix t) (k : ℕ) (I J : Axis (board t)) :
    (fields t (stage t c (k+1)) I J).length ≤ limit t := by
  apply length
  rw [advance]
  split
  · split
    · intro z hz
      cases hz
      exact (Nat.le_add_right _ _).trans (Nat.le_add_right _ _)
    split
    · intro z hz
      exact (certified t (meet_short _ _ _) z hz).trans
        ((Nat.le_add_left _ _).trans (Nat.le_add_right _ _))
    exact fun z hz => (alternatives_size t _ _ _ z hz).trans (Nat.le_add_left _ _)
  exact fun z hz => by contradiction

theorem pulse_size (c : Matrix t) (k : ℕ) (I J : Axis (board t)) :
    (fields t ((pulse t)^[k+1] c) I J).length ≤ limit t := by
  rw [Function.iterate_succ_apply']
  apply length
  exact fun z hz => (certified t (one_short _ _ _ _ _) z hz).trans
    ((Nat.le_add_left _ _).trans (Nat.le_add_right _ _))

variable {α β : Type} {Γ : Context α} {Δ : Context β} {a : α → Task}

theorem Input.limit_num (h : Input Γ a) : Num Γ (fun i => limit (a i)) := by
  have w := h.masks.width
  have u := w.mul w
  have n := h.masks.actual.count.congr (n := fun i => (a i).N.R.actual.length)
    fun _ => List.length_map _
  have b := (n.add u).add (h.masks.power.mul (u.add (Num.const _ 1)))
  have p := w.add (Num.const _ 1)
  exact ((Atom.Probe.space_num w b).add ((p.mul p).congr fun _ => (pow_two _).symm)).add
    (Num.const _ 1)

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.Outer
