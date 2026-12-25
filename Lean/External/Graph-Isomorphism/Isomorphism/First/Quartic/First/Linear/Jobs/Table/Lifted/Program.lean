module

public import Isomorphism.First.Quartic.First.Linear.Jobs.Table.Lifted.Series

@[expose] public section

/-!
# Physical solution of the lifted radical interval

Only the degree registers, original ambient data, the computed
radical profile and the starting row packet are visible. The
price and the semantic merge continuation provide no extra data.
The loop uses a computable upper bound on the interval width.
-/

noncomputable section

namespace GI.Quartic.TableRAM.Lifted.Cover.Traversal

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.ShortRead
open GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.Faithful GI.Tables GI.Tables.Fixed GI.Tables.Fixed.Radical
open GI.Quartic.TableRAM.Primitive
open GI.Vector.Homogeneous.Terminal
open Labelled.Subsets (Place Permit RunsAt)

open GI.RAM.First.Quartic.LabelStack
open GI.RAM.First.Labels (pair readPair writePair)
open Labelled
open Abelian.Traversal (steps steps_pos steps_mono trial_steps pay bill)

structure Start (z : Ground) where
  p : RowPacket z
  hb : (Node.bot z.y.x).group.comap z.D.project ≤ p.τ.toPerm.ker
  tree : Prefix (Node.bot z.y.x) z.y.z.base

namespace Start

variable {z : Ground} (s : Start z)

abbrev N := reserve z s.tree s.p.n
abbrev initial := s.p.entry (Node.bot z.y.x) (Affine.chain s.tree)
abbrev worker := Row.lower z.D z.S z.t z.place.hd s.tree z.y.z.solvable z.upper s.p.τ s.hb s.p.c

theorem small : Compact z.s (s.worker.run z.f) :=
  Row.lower_compact z.D z.S z.t z.place.hd s.tree z.y.z.solvable z.upper z.f
    z.upper_compact _ _ _

theorem output : (z.place.out s.worker).length ≤ s.N^7 :=
  (reserved z s.tree s.p.n).1.reply _ s.small

theorem trace : Trace (machine z) (space s.N) s.initial (z.place.out s.worker)
    (z.place.log s.worker) (steps s.N (s.N^6)) := by
  obtain ⟨h,hn,fit⟩ := reserved z s.tree s.p.n
  have run := prefix_route h s.tree fit s.p s.hb hn
  have hq : (Node.bot z.y.x).width z.y.z.base ≤ s.N :=
    ((Node.bot z.y.x).width_le_card _ s.tree.strict.le).trans
      ((z.y.z.toState.small_uniform).trans ((Nat.le_succ _).trans h.width))
  exact run.raise (steps_mono ((Nat.le_succ _).trans hn)
    (by rw [Nat.mul_one]; exact Nat.pow_le_pow_left hq _))

end Start

variable {α : Type} {Γ : Context α}

theorem space_num {N : α → ℕ} (h : Num Γ N) : Num Γ (fun i => space (N i)) := by
  let c := Num.const Γ
  have w := (((c 2).mul h).add (Cap.fixed_power h 14)).add (c 1)
  have slots := (h.mul h).mul h
  have head := ((c 2).mul w).add (c 2)
  have tasks := slots.mul (((c 2).mul ((h.add h).add h)).add (c 1))
  have replies := slots.mul (((c 2).mul (Cap.fixed_power h 7)).add (c 1))
  exact ((c 4).mul ((((w.add head).add (c 0)).add tasks).add replies)).add (c 10)

theorem run {z : α → Ground} (k : Ready Γ z)
    (s : ∀ i, Start (z i)) (series : Word Γ (fun i => Affine.series (s i).tree))
    (hp : Word Γ (fun i => (s i).p.packet))
    (port : Permit Γ (fun i => (z i).place) (fun i => (s i).worker)) :
    RunsAt Γ (fun i => (z i).place) (fun i => (s i).worker) := by
  have n : Num Γ (fun i => (s i).p.n) :=
    Restrict.rows_num (t := fun i => (s i).p.board.packet) hp
  let c := Num.const Γ
  have v := k.home.size
  have N : Num Γ (fun i => (s i).N) :=
    (((((c 16).add (v.add (c 1))).add (Cap.fixed_power v 2)).add
      ((Cap.fixed_power k.data.size 14).add (c 1))).add (n.add (c 1))).add series.length
  have clock := (Cap.fixed_power (N.add (c 1)) 2).mul (Cap.fixed_power N 6)
  have eff := Runs.effective (E := machine) executable k
    (l := fun i => (z i).place.log (s i).worker) port
  exact eff.plays (fun i => Stack.guarded (s i).trace
      ((z i).place.used (s i).worker) (fun _ h => h))
    (initial_word (b := fun i => (s i).p) (fun i => (s i).tree) series hp) (space_num N) clock (Cap.fixed_power N 7)
    (fun i => (s i).output)

end GI.Quartic.TableRAM.Lifted.Cover.Traversal


