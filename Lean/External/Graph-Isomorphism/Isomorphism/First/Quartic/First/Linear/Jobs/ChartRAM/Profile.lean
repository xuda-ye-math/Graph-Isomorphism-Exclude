module

public import Isomorphism.First.Quartic.First.Linear.Jobs.ChartRAM.Bounds
public import GIReduce.Bound.Ordinary.Nonprincipal.Units

@[expose] public section

/-!
# Common length estimates from a request profile

The root list contains one copy of every kernel generator at each
row. The invisible list has at most a quadratic list per row. Counting
both separately avoids an assumption on the size of the saved probe.
-/

namespace GI.Quartic.Large.Linear.Jobs.ChartRAM

open GI.Faithful.Ordinary.OrbitSolver GI.Tables

structure Profile (q : Query) (c : Counts) : Prop where
  full : q.n = c.chart
  top : q.s = c.top
  copies : q.copies = c.kernel
  indices : q.C.rows.length = c.rows
  rows : q.B.length = c.gens + c.rows * c.kernel
  roots : q.C.roots.length = c.rows * c.kernel
  invisible : q.C.invisible.length ≤ c.rows * c.cover^2
  first : q.r.first.length ≤ c.left
  second : q.r.second.generators.length ≤ c.right

namespace Profile

variable {q : Query} {c : Counts} {s : ℕ}

theorem fits (h : Profile q c) (hc : c.width ≤ s) (hm : q.measure ≤ s) :
    Fits q (s^8) := by
  obtain ⟨h₂,hw,ht,hr,hg,hk,hd⟩ := c.bounds
  have hs := h₂.trans hc
  have rise := hc.trans (Nat.le_self_pow (by decide : 8 ≠ 0) _)
  have large : 3 ≤ c.width := (by decide : 3 ≤ 16).trans (le_max_left _ _)
  have root := Size.mul (Size.one hr) (Size.one hk)
  have short : c.width^3 ≤ s^8 :=
    (Nat.pow_le_pow_left hc 3).trans (Nat.pow_le_pow_right (by omega) (by decide))
  exact ⟨large.trans rise,hm.trans (Nat.le_self_pow (by decide) _),
    h.full.le.trans (hd.trans rise),h.top.le.trans (ht.trans rise),
    h.copies.le.trans (hk.trans rise),h.indices.le.trans (hr.trans rise),
    h.rows.le.trans ((Size.plus h₂ (Size.one hg) root).trans short),
    h.roots.le.trans (root.trans (Size.up h₂ le_rfl (by decide : 2 ≤ 3) |>.trans short)),
    h.invisible.trans ((Size.mul (Size.one hr) (Nat.pow_le_pow_left hw 2)).trans short),
    h.first.trans (c.lists.2.1.trans (Nat.pow_le_pow_left hc 8)),
    h.second.trans (c.lists.1.trans ((Nat.pow_le_pow_left hc 7).trans
      (Nat.pow_le_pow_right (by omega) (by decide))))⟩

end Profile
end GI.Quartic.Large.Linear.Jobs.ChartRAM
