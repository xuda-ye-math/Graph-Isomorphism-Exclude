module

public import Isomorphism.First.Alternative.Kernel.Format
public import GIMachine.First.Prefix.Plain

@[expose] public section

/-!
# From owner labels to the terminal kernel on the bit machine

Only the query and the owner labels need to be available. Both words
remain unchanged. The selected generators are projected in table
order and compressed by the verified right-to-left scan.
-/

noncomputable section
namespace GI.RAM.FrameTable.Kernel

open GI.Faithful Formula First

def select (k : ℕ) := relocate 21 (26+k) (Prefix.program (26+k+30))
def shrink (k : ℕ) := relocate 21 (26+k) (Compress.Plain.program (26+k+30))

def selectCost (k n : ℕ) := Prefix.A (26+k+30) * (volume n)^Prefix.E
def shrinkCost (k n : ℕ) := Compress.Plain.A (26+k+30) * (volume n)^Compress.Plain.E

def program (k : ℕ) :=
  Program.seq (format k).load (.seq (select k) (.seq (format k).trim (shrink k)))

def cost (k n : ℕ) :=
  1 + (format k).left n + (1 + selectCost k n + (1 + (format k).right n + shrinkCost k n))

theorem cost_poly (k : ℕ) : Poly (cost k) := by
  have hs : Poly (selectCost k) := fixed_poly _ _
  have hc : Poly (shrinkCost k) := fixed_poly _ _
  have ht := ((Poly.const 1).add (format k).right_poly).add hc
  exact ((Poly.const 1).add (format k).left_poly).add (((Poly.const 1).add hs).add ht)

variable {d : ℕ} {x : Faithful.Input d} {p : Bound.Monomial} (t : Terminal x p)
    (k : ℕ) (s : State) (hh : Promotion.Spare k s)

include hh in
theorem select_run :
    RunsTo (select k) (s.set 21 (encoded t)) (s.set 21 (Promotion.list (fixed t)))
      (selectCost k x.degree) := by
  have h := relocate_run 21 (26+k) _ _ _ _
    (Prefix.run (26+k+30) t.m (Nat.le_add_right _ _) (extended t))
    (s.set 21 (encoded t)) (State.set_here ..) (hh.set (by decide) _) (by omega)
  rw [State.set_set] at h
  exact h.mono (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (prefix_units t) _))

include hh in
theorem shrink_run :
    RunsTo (shrink k) (s.set 21 (localList t)) (s.set 21 (Promotion.list (computed t)))
      (shrinkCost k x.degree) := by
  have h := relocate_run 21 (26+k) _ _ _ _
    (Compress.Plain.run (26+k+30) (stripped t))
    (s.set 21 (localList t)) (State.set_here ..) (hh.set (by decide) _) (by omega)
  rw [State.set_set] at h
  exact h.mono (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (compact_units t) _))

include hh in
theorem run (h₀ : s.reg 0 = x.payload.encode) (h₂₀ : s.reg 20 = Promotion.key t.cell)
    (h₂₁ : s.reg 21 = []) :
    RunsTo (program k) s (s.set 21 (Promotion.list (computed t))) (cost k x.degree) :=
  ((format k).load_run t s h₀ h₂₀ h₂₁ hh).seq ((select_run t k s hh).seq
    (((format k).trim_run t s h₂₀ hh).seq (shrink_run t k s hh)))

theorem actual (hs : Promotion.Ports k s) :
    RunsTo (program k) ((s.set 20 (Promotion.key t.cell)).set 0 x.payload.encode)
      (Promotion.request (installed t) s) (cost k x.degree) := by
  have h := run t k ((s.set 20 (Promotion.key t.cell)).set 0 x.payload.encode)
    ((hs.2.set (by decide) _).set (by decide) _) rfl rfl (hs.1 21 (by decide))
  rw [Promotion.request,installed_kernel,State.swap_set _ (show 21 ≠ 0 by decide)]
  exact h

end GI.RAM.FrameTable.Kernel
