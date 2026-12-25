module

public import GIMachine.Quartic.Affine.Principal.Record
public import GIMachine.First.Cap.Log

@[expose] public section

/-!
# Size of every restriction record

The bound uses only the visible counters of the root data. No chain
length, subgroup index or field size extension enters the loop space.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Principal

open Formula Image GI.Faithful GI.Vector.Affine

section One

variable {p d m : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    (M : GI.Vector.Affine.Frame.{0,0,0} p P d)

def space (m : ℕ) := p + m + M.coords.gens.length + M.coords.tests.length +
  M.gens.length + m*m + 2

variable {M} (u : M.G →* Perm m) (v : Descent.View M u) (r : M.Restriction)

private theorem numeric (p m g t l : ℕ) :
    let n := p + m + g + t + l + m*m + 2
    2 ≤ n ∧ p+1 ≤ n ∧ m+1 ≤ n ∧ max g t + 1 ≤ n ∧ max l (m*m) ≤ n := by
  dsimp only
  omega

private theorem framed_packet {a b n : ℕ} (hn : 2 ≤ n) (ha : a ≤ n^(5+2)) (hb : b ≤ n^16) :
    a + b ≤ n^17 := by
  have h := GI.Tables.Size.plus hn ha hb
  rw [show max (5+2) 16 + 1 = 17 by decide] at h
  exact h

include v in
theorem record_bound : (record u r).length ≤ (space M m)^17 := by
  let n := space M m
  obtain ⟨hn,hp,hm,ht,hg'⟩ := numeric p m M.coords.gens.length M.coords.tests.length M.gens.length
  have hw : M.width+1 ≤ n := ht
  have hg : r.child.gens.length ≤ n := by
    apply r.short.trans
    rw [v.size,pow_two]
    exact hg'
  have hc := Nat.succ_le_succ r.narrow |>.trans hw
  have htest : r.child.coords.tests.length ≤ n :=
    (le_max_right _ _).trans ((Nat.le_succ _).trans hc)
  have hrows : (projection r).length ≤ n^5 := by
    refine rows_bound r.child.coords hn ((Nat.le_succ _).trans hp) htest
      (M.coords.gens.map r.project) ?_
    rw [List.length_map]
    exact (le_max_left _ _).trans ((Nat.le_succ _).trans hw)
  rw [record,List.length_append]
  exact framed_packet hn (frame_bound hn hrows)
    (packet_bound (u.comp r.embed) (zeroJob r.child) hn hp hm hc hg)

end One

variable {α : Type} {Γ : Context α} {p d m : α → ℕ} [∀ a, Fact (p a).Prime]
    {P : α → Type} [∀ a, Fintype (P a)]
    {M : ∀ a, GI.Vector.Affine.Frame.{0,0,0} (p a) (P a) (d a)}
    {u : ∀ a, (M a).G →* Perm (m a)} {x : ∀ a, Job (M a)}

theorem space_num (h : Data Γ u x) :
    Num Γ (fun a => space (M a) (m a)) :=
  (((((h.prime.add h.degree).add h.height).add h.width).add h.count).add
    (h.degree.mul h.degree)).add (Num.const Γ 2)

theorem bound_num (h : Data Γ u x) :
    Num Γ (fun a => (space (M a) (m a))^17) :=
  Cap.fixed_power (space_num h) 17

end GI.RAM.First.Quartic.Inflation.Affine.Principal
