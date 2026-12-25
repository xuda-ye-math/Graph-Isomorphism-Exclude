module

public import Isomorphism.Enumeration.Lower.Encoding
public import Isomorphism.Enumeration.Lower.Assembly
public import Isomorphism.Enumeration.Tables.Labels
public import Isomorphism.First.Caller.Active.Run
public import GIMachine.First.Quartic.Radical.Rows
public import GIMachine.First.Quartic.Radical.Shared
public import GIMachine.First.Quartic.LabelScheme.Profile
public import GIMachine.First.Quartic.Radical.Budget
public import GIReduce.Table.Fixed.Represented.Table
public import GIMachine.First.Quartic.Tables.Extended
public import GIMachine.First.Cap.Power

@[expose] public section

/-!
# Paying for the unary allowance of the listed solver

One power of two bounds both the cluster-subset enumeration and the
local permutation orders. Its exponent uses the number of clusters and
the width read from the degree. The resulting unary word has polynomial
length in the caller's existing reserve.
-/

namespace GI.Enumeration.Table.Transitive

open GI.Graph.FirstPlans.Frame GI.Graph.FirstPlans.Frame.Layers
open GI.RAM GI.RAM.Formula GI.Tables

def capacity (N : ℕ) := ((16 + N) ^ 2) ^ 26 * (16 + N) * (16 + N) ^ 20317

theorem capacity_poly : Poly capacity := by
  have t := (Poly.const 16).add Poly.input
  exact ((First.Stage.power (First.Stage.power t 2) 26).mul t).mul (First.Stage.power t 20317)

theorem round {n : ℕ} (h : 1 < n) : 2 ^ Nat.clog 2 n ≤ n ^ 2 := by
  have h' := Nat.pow_pred_clog_lt_self 2 h
  calc
    _ ≤ 2 ^ ((Nat.clog 2 n).pred + 1) :=
      Nat.pow_le_pow_right (by decide)
        (Nat.succ_pred_eq_of_pos (Nat.clog_pos (by decide : 1 < 2) h)).symm.le
    _ = 2 ^ (Nat.clog 2 n).pred * 2 := Nat.pow_succ ..
    _ ≤ n * n := Nat.mul_le_mul h'.le h
    _ = n ^ 2 := (pow_two n).symm

private theorem order {u d N C : ℕ} (hu : u ≤ C * degreeExponent d) (hs : 2 ^ (degreeExponent d) ≤ N) :
    2 ^ u ≤ (16 + N) ^ C := by
  refine (Nat.pow_le_pow_right (by decide : 0 < 2) hu).trans ?_
  rw [Nat.mul_comm C,Nat.pow_mul]
  exact Nat.pow_le_pow_left (hs.trans (Nat.le_add_left N 16)) C

theorem capacity_estimate {d m b N : ℕ} (hd : 5 ≤ d)
    (hb : b ≤ 16 + N) (hm : m ≤ 26 * Nat.clog 2 b + 1)
    (hs : workScale d ≤ N) :
    2 ^ (m + Fixed.Enumeration.width d) ≤ capacity N := by
  have hc : 2 ^ Nat.clog 2 b ≤ (16 + N) ^ 2 :=
    (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.clog_mono_right 2 hb)).trans
      (round (by omega))
  have hc' : 2 ^ m ≤ ((16 + N) ^ 2) ^ 26 * (16 + N) := by
    refine (Nat.pow_le_pow_right (by decide : 0 < 2) hm).trans ?_
    rw [Nat.pow_succ,Nat.mul_comm 26,Nat.pow_mul]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left hc _) (by omega)
  have hu : 2 ^ Fixed.Enumeration.width d ≤ (16 + N) ^ 20317 :=
    order (Fixed.Enumeration.width_le hd) hs
  rw [Nat.pow_add]
  exact Nat.mul_le_mul hc' hu

variable {r : Rates} (j : Lower.Case r)

abbrev height := (Layers.Enumeration.marks r j.hd j.x).m + Fixed.Enumeration.width j.d

def allowance := 2 ^ height j

theorem allowance_le : allowance j ≤ capacity j.N :=
  capacity_estimate j.hd (j.rows.trans j.bound) (Fixed.Enumeration.Labels.clusters j.hd j.z)
    (by unfold Lower.Case.N Layers.Enumeration.reserve; omega)

theorem clusters_le : 2 ^ (Layers.Enumeration.marks r j.hd j.x).m ≤ allowance j :=
  Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _)

theorem width_le : 2 ^ Fixed.Enumeration.width j.d ≤ allowance j :=
  Nat.pow_le_pow_right (by decide) (Nat.le_add_left _ _)

end GI.Enumeration.Table.Transitive

/-!
# One transitive call as a labelled scheme

The ambient presentation carries the auxiliary identities in its
logical base only. The physical input uses the original packet, and
the same scoped numbering serves both row and point actions.
-/

noncomputable section

namespace GI.Enumeration.Table.Transitive

open GI.Graph.FirstPlans.Frame GI.Graph.FirstPlans.Frame.Layers
open GI.RAM GI.RAM.First.Quartic GI.Tables
open GI.Tables.Fixed.Enumeration.Labels (policy kernel)

structure Call (r : Rates) where
  j : Lower.Case r
  k : ℕ
  τ : j.Action k
  gate : j.Gate j.z.base τ
  c : j.Grid k
  pos : 1 ≤ k
  transitive : ∀ b, ∃ u, τ.act ⟨0,pos⟩ u = b
  rows : k ≤ j.size ^ 4
  small : SmallCells j.w.p c

namespace Call

variable {r : Rates} (v : Call r)

abbrev start : Fin v.k := ⟨0,v.pos⟩
abbrev U := Fixed.Enumeration.width v.j.d
abbrev m := (Layers.Enumeration.marks r v.j.hd v.j.x).m
abbrev n := (v.U + 1) * (Layers.Enumeration.marks r v.j.hd v.j.x).n
abbrev ρ := Layers.Enumeration.points r v.j.hd v.j.x
abbrev P := Layers.Enumeration.layer r v.j.hd v.j.x
abbrev R := v.j.scope.base
abbrev rate := Fixed.Enumeration.baseRates r v.j.d
abbrev hd : 1 ≤ v.j.d := (by decide : 1 ≤ 5).trans v.j.hd
abbrev side := Label.Orbit.rows v.j.scope v.τ v.start
abbrev mode := policy v.j.hd v.j.z v.j.proj v.j.main
abbrev hn := Fixed.Enumeration.Labels.rows v.j.hd v.j.z
abbrev hb : v.ρ.toPerm.ker ≤ v.τ.toPerm.ker := (kernel v.j.hd v.j.z v.j.proj).le.trans v.gate
abbrev z := Label.Orbit.problem v.j.scope v.τ v.start v.hb

abbrev built := v.z.build v.j.scope v.rate v.j.t v.side v.side v.mode (Label.Orbit.active v.hn)
abbrev plan := v.built.plan
abbrev command := Label.Orbit.transitive v.j.scope v.rate v.j.t v.hd v.τ v.start v.hn
  v.mode v.hb v.c

def B : Active.Base where
  G := v.j.w.baseGroup
  d := v.j.d
  hd := v.hd
  p := v.j.w.p
  R := v.j.extended
  W := v.j.R
  same := rfl
  padding := ⟨_,rfl⟩
  r := v.rate
  t := v.j.t
  f := v.j.g
  valid := v.j.valid
  N := v.j.d + v.j.d * v.j.w.p + 1 + allowance v.j
  room := Nat.le_add_right _ _

def D : Active.Domain where
  B := v.B
  H := v.j.x.acting
  S := v.j.scope

def input := (Layers.Enumeration.headerSpec r).input v.j.hd v.j.x v.τ v.c
def original := Orbits.bits v.j.w v.j.h v.j.hf
def paired := First.Labels.pair v.original v.input
def withCount (h : ℕ) := Codec.nat.put h ++ v.paired

def output := v.j.answer (v.command.run v.j.g)
def log : List v.B.Request := v.command.requests v.j.g

end Call

end GI.Enumeration.Table.Transitive

end

/-!
# Bounds for the initial labelled scheme

The visible allowance becomes a common bound for the point domains,
the local image orders, both row volumes, and the sizes of all names.
The plan is the original one, including its chosen generator order.
-/

namespace GI.Enumeration.Table.Transitive.Call

open GI.RAM GI.RAM.First.Quartic.Transitive GI.Tables

variable {r : Rates} (v : Call r)

def W := budget r.operation v.j.size v.j.w.p v.n v.k (allowance v.j)
abbrev scale := v.z.scale v.j.scope v.rate v.j.t v.side v.side v.m v.U

theorem side_length : v.side.rows.length = v.k := List.length_finRange

theorem scale_le_W : v.scale ≤ v.W := by
  have hg : v.j.scope.gens.length ≤ v.j.size :=
    (Fixed.Represented.gens_length v.j.x).trans
      ((Nat.pow_le_pow_right (lt_of_lt_of_le (by decide) (v.j.t.min_measure v.j.R))
        (by decide : 3 ≤ 14)).trans v.j.enlarged)
  have ha : v.z.actors.gens.length ≤ v.j.w.p ^ 2 :=
    Label.Orbit.stabilizer_length v.j.scope v.τ v.start
  have hc : v.z.common.gens.length ≤ v.j.w.p ^ 2 := v.j.scope.length
  unfold scale Label.Input.scale Label.Input.baseSize
  rw [v.side_length]
  exact scale_le (n := v.n) (k := v.k) r.operation v.m v.U hg ha hc

theorem expansion : Label.allowance v.m v.U ≤ v.W :=
  (v.z.expansion v.j.scope v.rate v.j.t v.side v.side v.m v.U).trans v.scale_le_W

theorem clusters : 2 ^ v.m ≤ v.W := Label.allowance_clusters.trans v.expansion

theorem local_order : 2 ^ v.U ≤ v.W := Label.allowance_local.trans v.expansion

theorem points : v.n ≤ v.W :=
  (v.z.points_count v.j.scope v.rate v.j.t v.side v.side v.m v.U).trans v.scale_le_W

theorem volume : v.side.rows.length * Label.allowance v.m v.U ≤ v.W :=
  (v.z.source_size v.j.scope v.rate v.j.t v.side v.side v.m v.U).trans v.scale_le_W

theorem bounded : v.plan.BoundedBy v.j.d v.W :=
  bounded_mono v.built.bounded v.scale_le_W

theorem fits : v.plan.Fits v.n (Label.allowance v.m v.U) := by
  simpa only [Finset.card_univ,Fintype.card_fin] using v.built.fits

theorem listed : Fixed.Quartic.ListedLayer v.P v.j.d :=
  Fixed.Enumeration.Labels.listed v.j.hd v.j.z v.j.proj v.j.main

theorem small_grid : Label.Small v.j.w.p v.c := v.small

end GI.Enumeration.Table.Transitive.Call

/-!
# Recovering visible data from a transitive input

The external table and the row table remain independent. The first
yields the enlarged logical measure and the ambient generators. The
second gives the current scope and its action on the rows.
-/

namespace GI.Enumeration.Table.Transitive.Call

open GI.RAM GI.RAM.Formula GI.RAM.First.Quartic
open GI.Tables GI.Graph.FirstPlans.Frame GI.Graph.FirstPlans.Frame.Layers

variable {r : Rates} {α : Type} {Γ : Context α} (e : α → Call r)

structure Visible (Γ : Context α) (e : α → Call r) : Prop where
  ambient : Word Γ (fun i => ((e i).j.t.packet (e i).j.R).encode)
  header : Word Γ (fun i => Transitive.raw (e i).R (e i).P)
  rows : Word Γ (fun i => (Transitive.square (e i).R (e i).τ (e i).c).encode)

private theorem presentation {G H : Type} [Group G] [Group H] {d p : ℕ}
    {R : Faithful.Numbered d p G} (t : GI.Tables.Input G) (S : Fixed.Scope R H) :
    (Fixed.Power.scope S t 13).base = S.base := rfl

private theorem encoded (v : Call r) : v.input =
    First.Labels.pair (Transitive.raw v.R v.P) (Transitive.square v.R v.τ v.c).encode := by
  have eq : v.R = v.j.x.scope.base := presentation v.j.t v.j.x.scope
  rw [eq]
  simp only [input,Header.input,Header.framed,Layers.Enumeration.headerSpec,Layers.Enumeration.header,
    First.Labels.pair,First.Labels.frame,Transitive.square,packet,columns,
    Transitive.raw,Restriction.parents,Restriction.columns,P,Layers.Enumeration.layer,
    Fixed.Enumeration.Labels.layer,Fixed.Quartic.Copies.layer,Layer.comap,Layers.Enumeration.marks,
    Layers.Enumeration.points]

theorem visible (h : Word Γ (fun i => (e i).paired)) : Visible Γ e := by
  unfold paired at h
  have a := First.Labels.readPair h
  have b : Word Γ (fun i => First.Labels.pair (Transitive.raw (e i).R (e i).P)
      (Transitive.square (e i).R (e i).τ (e i).c).encode) := a.2.congr (fun i => encoded (e i))
  exact ⟨a.1,(First.Labels.readPair b).1,(First.Labels.readPair b).2⟩

namespace Visible

variable {e} (h : Visible Γ e)

include h

theorem p : Num Γ (fun i => (e i).j.w.p) := First.Restrict.degree_num h.ambient
theorem k : Num Γ (fun i => (e i).k) := First.Restrict.rows_num h.rows

theorem size : Num Γ (fun i => (e i).j.size) :=
  Transitive.measure (fun i => (e i).j.R) (fun i => (e i).j.t) h.ambient

theorem n : Num Γ (fun i => (e i).n) := by
  have a := h.header
  unfold Transitive.raw at a
  exact (First.Labels.readNat (First.Labels.readNat a).2).1

theorem m : Num Γ (fun i => (e i).m) := by
  have a := h.header
  unfold Transitive.raw at a
  exact (First.Labels.readNat (First.Labels.readNat (First.Labels.readNat a).2).2).1

theorem ambient_generators : First.Image.PermList Γ
    (fun i => (e i).j.R.gens.map (e i).j.R.action) := by
  have c : First.Scan.Batch Γ (fun i =>
      (e i).j.R.gens.map ((e i).j.R.action.prod (e i).j.t.action.toPerm)) :=
    First.Restrict.columns_word h.ambient
  exact Transitive.generators (fun i => (e i).j.R) (fun i => (e i).j.t.action)
    h.p (First.Restrict.rows_num h.ambient) c

theorem row_generators : First.Image.PermList Γ
    (fun i => (e i).R.gens.map (e i).R.action) := by
  have c := First.Restrict.columns_word h.rows
  simp only [First.Restrict.columns,Transitive.square] at c
  exact Transitive.generators (fun i => (e i).R) (fun i => (e i).τ) h.p h.k c

theorem domain : Word Γ (fun i => (e i).D.header) := by
  simp only [D,Active.Domain.header,Active.Base.header,B]
  have out := (h.p.put.append h.ambient_generators).append h.row_generators
  exact out

theorem shared : Word Γ (fun i => Restriction.shared (e i).R (e i).P) :=
  (Transitive.shared (fun i => (e i).R) (fun i => (e i).P) h.header).2

theorem rect : Word Γ (fun i => Restriction.rect (e i).R (e i).side (e i).side (e i).c) :=
  Transitive.rect (fun i => (e i).j.scope) (fun i => (e i).τ) (fun i => (e i).start)
    (fun i => (e i).c) (fun i => (e i).transitive) (Num.const _ 0) h.rows

theorem names : Word Γ (fun i => Restriction.names (e i).R (e i).z) :=
  Transitive.names (fun i => (e i).j.scope) (fun i => (e i).τ) (fun i => (e i).start)
    (fun i => (e i).c) (fun i => (e i).transitive) (Num.const _ 0) h.rows
    (fun i => (e i).ρ) (fun i => (e i).hb)

end Visible

end GI.Enumeration.Table.Transitive.Call

/-!
# Expanding the unary allowance before the labelled call

The exponent is a formula in the degree and the compact action header.
Its power is then evaluated by a fixed RAM loop. Only this expansion
requires an output-sensitive charge before the scheme is compiled.
-/

namespace GI.Enumeration.Table.Transitive.Call

open GI.Graph.FirstPlans.Frame GI.Graph.FirstPlans.Frame.Layers
open GI.RAM GI.RAM.Formula GI.RAM.First.Sweep GI.Tables

variable (r : Rates)

theorem exponent :
    First.Labels.Transform (fun v : Call r => Codec.nat.put v.B.d ++ v.paired)
      (fun v => v.withCount (height v.j)) := by
  intro α Γ e h
  obtain ⟨hd,h⟩ := First.Labels.readNat h
  have vis := visible e h
  have read : Num Γ (fun i => (e i).j.d) := hd.congr (fun _ => rfl)
  exact (vis.m.add (First.Enumeration.width_num read)).put.append h

theorem expand : Active.Run B
    (fun v : Call r => v.withCount (height v.j))
    (fun v => v.withCount (allowance v.j)) (fun _ => []) := by
  refine ⟨0,fun deg _ _ => ⟨.basic First.Cap.power,fun t => 32 * (t+1)^2,
    ⟨32,2,fun _ => le_rfl⟩,?_⟩⟩
  intro v t ht _ s hs
  have run := First.Cap.power_run (height v.j) v.paired (s.set 0 (v.withCount (height v.j)))
    (State.set_here ..) (hs.1 2 (.inl (by decide))) (hs.1 3 (.inl (by decide)))
    (hs.1 4 (.inl (by decide)))
  rw [State.set_set] at run
  have ha : allowance v.j ≤ t := (Nat.le_add_left _ _).trans ht
  exact LocalRun.basic (run.mono (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
    (Nat.add_le_add_right ha _) _)))

private theorem combine {ι : Type} (D : ι → Active.Base) (x y z : ι → Bits)
    (h : First.Labels.Transform (fun i => Codec.nat.put (D i).d ++ x i) y)
    (g : Active.Run D y z (fun _ => [])) :
    Active.Run D x z (fun _ => []) := by
  have pre := (Active.Run.degree D x).before (z := y) h
  exact pre.seq g

theorem power : Active.Run B paired
    (fun v : Call r => v.withCount (allowance v.j)) (fun _ => []) :=
  combine (B (r := r)) paired (fun v => v.withCount (height v.j))
    (fun v => v.withCount (allowance v.j)) (exponent r) (expand r)

end GI.Enumeration.Table.Transitive.Call
