module

public import Isomorphism.SingleExponential.Auxiliary.Site.Front

@[expose] public section

/-!
# Wire format for balanced common histories

The common basis stays fixed during restriction. The current algebra
is described by its spanning rows. The label lists stay fixed as well,
so it suffices to retain the lift values in the same order.
-/

noncomputable section

namespace GI.RAM.Auxiliary.SingleExponential.Double.Site.Prepared

open Formula First First.Image GI.Faithful GI.RAM.Quartic
open GI.Auxiliary.SingleExponential GI.FiniteAlgebra Module MulOpposite
open GI.Auxiliary.SingleExponential.Recursion GI.Auxiliary.SingleExponential.Model
open GI.Position.Batches GI.Auxiliary.Projection BasisRAM
open scoped GI.RAM.Auxiliary.SingleExponential.Double.Job
open GI.Auxiliary.Common GI.Auxiliary.Common.Regular

attribute [local instance] GI.Auxiliary.Projection.Common.finite

section

variable {w : Site} (t : w.Prepared)

abbrev History (C : Subalgebra (ZMod w.j.p) t.M) :=
  Record t.first t.second t.route.answer C

def store {C : Subalgebra (ZMod w.j.p) t.M} (u : t.History C) : Bits :=
  join (join (matrix t.first.common u.rows.list) (vector t.first.common u.target.val))
    (join (matrix t.first.common u.first.rows) (matrix t.second.common u.second.rows))

def packet (r : t.Ready) := t.store r.2.val

def height := t.initialRank + (t.first.gens.length + t.second.gens.length)

def cell := t.initialRank + 1 + t.initialRank * w.j.p

def cap := Elimination.capacity w.j.p t.height t.initialRank

def capacity := 7 * t.cap + 2 * t.cell + 4

end

private theorem joined (a b : Bits) :
    (join a b).length = 2*a.length + 1 + b.length := by
  rw [join,First.Quartic.Inflation.Affine.Mixed.Replay.wrap,List.length_append,
    List.length_append,Codec.nat_length]
  omega

private theorem joined_size {a b c d : Bits} {m n : ℕ}
    (ha : a.length ≤ m) (hb : b.length ≤ m) (hc : c.length ≤ m) (hd : d.length ≤ n) :
    (join (join a d) (join b c)).length ≤ 7 * m + 2 * n + 4 := by
  rw [joined,joined,joined]
  omega

section

variable {p d : ℕ} [Fact p.Prime]
    {M : Type} [AddCommGroup M] [Module (ZMod p) M]
    {N : Type} [AddCommGroup N] [Module (ZMod p) N]

private theorem matrix_bound (b : Basis (Fin d) (ZMod p) M) (l : List M)
    {k : ℕ} (hl : l.length ≤ k) :
    (matrix b l).length ≤ Elimination.capacity p k d := by
  have h := Elimination.rows_length (axes b).tests l
  have he : (axes b).tests.length = d := by
    simp only [axes,Coordinates.fromBasis,List.length_map,List.length_finRange]
  rw [he] at h
  exact h.trans (Nat.add_le_add (Nat.add_le_add_right hl _) (Nat.mul_le_mul_right _ hl))

private theorem four_bound (a : Basis (Fin d) (ZMod p) M) (b : Basis (Fin d) (ZMod p) N)
    (l : List M) (y : M) (s : List M) (r : List N) {u v : ℕ}
    (hl : l.length ≤ d) (hs : s.length = u) (hr : r.length = v) :
    (join (join (matrix a l) (vector a y)) (join (matrix a s) (matrix b r))).length ≤
      7 * Elimination.capacity p (d + (u + v)) d + 2 * (d + 1 + d*p) + 4 := by
  apply joined_size
  · exact matrix_bound _ _ (hl.trans (Nat.le_add_right _ _))
  · exact matrix_bound _ _ (by omega)
  · exact matrix_bound _ _ (by omega)
  have h := Coeff.vector_length (axes a).tests (fun f => f y)
  simp only [axes,Coordinates.fromBasis,List.length_map,List.length_finRange] at h
  exact h

end

private theorem record_bound {p d n : ℕ} [Fact p.Prime]
    {V : Type} [AddCommGroup V] [Module (ZMod p) V]
    {M : Type} [Ring M] [Algebra (ZMod p) M] [Finite M]
    {G H : Type} [Group G] [Group H] {A : Side (ZMod p) G V} {B : Side (ZMod p) H V}
    {R : Regular (ZMod p) V M} {f : R.Endpoint A n d} {g : R.flip.Endpoint B n d}
    {T : Set (G × H)} {C : Subalgebra (ZMod p) M} (u : Record f g T C) :
    (join (join (matrix f.common u.rows.list) (vector f.common u.target.val))
      (join (matrix f.common u.first.rows) (matrix g.common u.second.rows))).length ≤
      7 * Elimination.capacity p (d + (f.gens.length + g.gens.length)) d +
        2 * (d + 1 + d*p) + 4 :=
  four_bound (u := f.gens.length) (v := g.gens.length)
    f.common g.common u.rows.list u.target.val u.first.rows u.second.rows u.rows.short
    (by rw [Supports.Lifts.rows,List.length_map,u.first_length])
    (by rw [Supports.Lifts.rows,List.length_map,u.second_length])

section

variable {w : Site} (t : w.Prepared)

theorem store_size {C : Subalgebra (ZMod w.j.p) t.M} (u : t.History C) :
    (t.store u).length ≤ t.capacity :=
  record_bound u

theorem packet_size (r : t.Ready) : (t.packet r).length ≤ t.capacity :=
  t.store_size r.2.val

end

structure Stored {α : Type} (Γ : Formula.Context α) (w : α → Site)
    (t : ∀ i, (w i).Prepared) {C : ∀ i, Subalgebra (ZMod (w i).j.p) (t i).M}
    (u : ∀ i, (t i).History (C i)) : Prop where
  rows : Word Γ (fun i => matrix (t i).first.common (u i).rows.list)
  target : Word Γ (fun i => vector (t i).first.common (u i).target.val)
  left : Word Γ (fun i => matrix (t i).first.common (u i).first.rows)
  right : Word Γ (fun i => matrix (t i).second.common (u i).second.rows)

section

variable {α β : Type} {Γ : Formula.Context α} {Δ : Formula.Context β} {w : α → Site}
    {t : ∀ i, (w i).Prepared} {C : ∀ i, Subalgebra (ZMod (w i).j.p) (t i).M}
    {u : ∀ i, (t i).History (C i)}

theorem Stored.word (h : Stored Γ w t u) : Word Γ (fun i => (t i).store (u i)) :=
  join_word (join_word h.rows h.target) (join_word h.left h.right)

theorem Stored.read (h : Word Γ (fun i => (t i).store (u i))) : Stored Γ w t u :=
  ⟨(read_join (read_join h).1).1,(read_join (read_join h).1).2,
    (read_join (read_join h).2).1,(read_join (read_join h).2).2⟩

theorem Stored.weaken (h : Stored Γ w t u) {e : β → α} (f : Inclusion Γ Δ e) :
    Stored Δ (fun i => w (e i)) (fun i => t (e i)) (fun i => u (e i)) :=
  ⟨h.rows.weaken f,h.target.weaken f,h.left.weaken f,h.right.weaken f⟩

theorem Visible.weaken (h : Visible Γ w t) {e : β → α} (f : Inclusion Γ Δ e) :
    Visible Δ (fun i => w (e i)) (fun i => t (e i)) :=
  ⟨⟨h.route.input.weaken f,Shown.weaken h.route.left f,Shown.weaken h.route.right f⟩,
    ⟨⟨h.common.live.input.weaken f,h.common.live.state.weaken f⟩,h.common.value.weaken f⟩⟩

end

end GI.RAM.Auxiliary.SingleExponential.Double.Site.Prepared
