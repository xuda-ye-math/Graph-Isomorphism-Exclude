module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Mail.Packet
public import GIMachine.Quartic.Elimination.Size
public import GIMachine.First.Atom.Probe.Orbit

@[expose] public section

/-!
# Uniform packet capacity for prime-field jobs

A single bound on the dimensions, field order and generator counts controls
the actual stored packet. In particular, none of the bounds involve the
order of either group.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.Mail

open Formula Image GI.RAM.Quartic GI.Faithful
open Mixed.Prime (Job)
open Mixed.Replay (wrap receipts)

variable {α : Type} {Γ : Context α} {m n : α → ℕ}

def join (u v : ℕ) := u + 1 + u + v

private theorem pairing {a b : Bits} {u v : ℕ} (ha : a.length ≤ u) (hb : b.length ≤ v) :
    (pair a b).length ≤ join u v := by
  simp only [pair, wrap, List.length_append, Codec.nat_length]
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_right ha _) ha) hb

private theorem joining (hu : Num Γ m) (hv : Num Γ n) :
    Num Γ (fun i => join (m i) (n i)) :=
  ((hu.add (Num.const _ 1)).add hu).add hv

def bundle (u v : ℕ) := u + 1 + (2*v + 1)*u

private theorem collecting (hu : Num Γ m) (hv : Num Γ n) :
    Num Γ (fun i => bundle (m i) (n i)) :=
  (hu.add (Num.const _ 1)).add ((((Num.const _ 2).mul hv).add (Num.const _ 1)).mul hu)

private theorem items (xs : List Bits) (v : ℕ) (h : ∀ y ∈ xs, y.length ≤ v) :
    (xs.flatMap wrap).length ≤ (2*v + 1)*xs.length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hx := h x List.mem_cons_self
    have hs := ih fun y hy => h y (List.mem_cons_of_mem x hy)
    simp only [List.flatMap_cons,List.length_append,wrap,Codec.nat_length,
      List.length_cons,Nat.mul_add,Nat.mul_one]
    omega

private theorem array {xs : List Bits} {u v : ℕ}
    (hlen : xs.length ≤ u) (h : ∀ y ∈ xs, y.length ≤ v) :
    (receipts (xs.map id)).length ≤ bundle u v := by
  rw [List.map_id, receipts, List.length_append, Codec.nat_length]
  exact Nat.add_le_add (Nat.add_le_add_right hlen _)
    ((items xs v h).trans (Nat.mul_le_mul_left _ hlen))

def line (m : ℕ) := m + 1 + m * m

private theorem line_num (h : Num Γ m) : Num Γ (fun i => line (m i)) :=
  (h.add (Num.const _ 1)).add (h.mul h)

local infixr:64 " ⊙ " => join

def limit (m : ℕ) :=
  let u := m+1
  let perms := Atom.Probe.space (m+m) m
  let mat := bundle m (Elimination.capacity m m m)
  (u ⊙ u ⊙ u ⊙ u ⊙ u) ⊙ (perms ⊙ perms ⊙ line m ⊙ m ⊙ bundle m m) ⊙
    (line m ⊙ line m ⊙ mat ⊙ mat)

theorem limit_num (hm : Num Γ m) : Num Γ (fun i => limit (m i)) :=
  let u := hm.add (Num.const _ 1)
  let p := Atom.Probe.space_num (hm.add hm) hm
  let r := line_num hm
  let B := collecting hm (Elimination.capacity_num hm hm hm)
  joining (joining u (joining u (joining u (joining u u))))
    (joining (joining p (joining p (joining r (joining hm (collecting hm hm)))))
      (joining r (joining r (joining B B))))

private theorem ranks (t : Job) (m : ℕ) (hd : t.N.degree ≤ m) (hb : t.B.b ≤ m) :
    (EqualizerRAM.anchors t.N.R t.B.v).length ≤ line m := by
  unfold EqualizerRAM.anchors EqualizerRAM.ranks
  apply (Codec.nat.list_length_le _ m ?_).trans
  · rw [List.length_map,GI.Position.Equalizer.Ordered.length]
    exact Nat.add_le_add (Nat.add_le_add_right hd _) (Nat.mul_le_mul_right _ hd)
  intro u hu
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp hu
  rw [Codec.nat_length]
  exact Nat.le_trans (t.B.v (t.N.R.domain.anchor j)).isLt hb

private theorem permutations (t : Job) (m : ℕ) (hd : t.N.degree ≤ m) (hb : t.B.b ≤ m)
    (xs : List (Perm t.a.width)) (hlen : xs.length ≤ m) :
    ((Codec.permutation t.a.width).list.put xs).length ≤ Atom.Probe.space (m+m) m := by
  apply (Atom.Probe.list_size xs hlen).trans
  have w : t.a.width+1 ≤ m+m+1 := Nat.add_le_add_right (Nat.add_le_add hd hb) _
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.mul_le_mul w w)) _

private theorem dims (t : Job) (m : ℕ) (hn : t.N.n ≤ m) :
    t.r.tests.length ≤ m ∧ t.r.gens.length ≤ m := by
  simp only [Prime.Job.r, GI.FiniteAlgebra.Coordinates.fromBasis,
    List.length_map, List.length_finRange]
  exact ⟨hn,hn⟩

private theorem row (t : Job) (m : ℕ) (hp : t.B.p ≤ m) (hn : t.N.n ≤ m) (x : t.N.V) :
    (t.row x).length ≤ line m := by
  have k := (dims t m hn).1
  exact (Coeff.vector_length t.r.tests (fun f => f x)).trans
    (Nat.add_le_add (Nat.add_le_add_right k _) (Nat.mul_le_mul k hp))

private theorem rows (t : Job) (m : ℕ) (hp : t.B.p ≤ m) (hn : t.N.n ≤ m)
    (xs : List t.N.V) (hl : xs.length ≤ m) :
    (t.rows xs).length ≤ Elimination.capacity m m m := by
  have k := (dims t m hn).1
  exact (Elimination.rows_length t.r.tests xs).trans (Nat.add_le_add
    (Nat.add_le_add_right hl _) (Nat.mul_le_mul hl
      (Nat.add_le_add (Nat.add_le_add_right k _) (Nat.mul_le_mul k hp))))

private theorem unary_size {u m : ℕ} (h : u ≤ m) : (Codec.nat.put u).length ≤ m+1 := by
  rw [Codec.nat_length]
  exact Nat.add_le_add_right h _

theorem bound (t : Job) (m : ℕ) (hp : t.B.p ≤ m) (hn : t.N.n ≤ m) (hc : t.N.m ≤ m)
    (hd : t.N.degree ≤ m) (hb : t.B.b ≤ m) (ha : t.N.R.ambient.length ≤ m)
    (hg : t.N.R.actual.length ≤ m) : (packet t).length ≤ limit m := by
  have all (I : Finset (Mixed.Cover.board t.a).X) :
      ((Mixed.Cover.board t.a).code I).length ≤ m :=
    ((Mixed.Cover.board t.a).length I).le.trans hd
  have fibers : (receipts ((Mixed.Cover.fibers t.a).map id)).length ≤ bundle m m := by
    apply array
    · rw [Mixed.Cover.fibers,List.length_ofFn]
      exact hd
    intro y hy
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hy
    exact all _
  have A : (coefficients t).length ≤ bundle m (Elimination.capacity m m m) := by
    apply array
    · rw [List.length_ofFn]
      exact hc
    intro y hy
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hy
    exact rows t m hp hn _ (by rw [List.length_map,List.length_finRange]; exact hn)
  have B : (actions t).length ≤ bundle m (Elimination.capacity m m m) := by
    apply array
    · rw [List.length_map]
      exact ha
    intro y hy
    obtain ⟨g,_,rfl⟩ := List.mem_map.mp hy
    exact rows t m hp hn _ (by rw [List.length_map]; exact (dims t m hn).2)
  unfold packet header groups vectors limit
  exact pairing
    (pairing (unary_size hp) (pairing (unary_size hn) (pairing (unary_size hc)
      (pairing (unary_size hd) (unary_size hb)))))
    (pairing
      (pairing (permutations t m hd hb _ (by rw [List.length_map]; exact hg))
        (pairing (permutations t m hd hb _ (by erw [List.length_map]; exact ha))
          (pairing (ranks t m hd hb) (pairing (all _) fibers))))
      (pairing (row t m hp hn t.N.x) (pairing (row t m hp hn t.N.y) (pairing A B))))

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.Mail
