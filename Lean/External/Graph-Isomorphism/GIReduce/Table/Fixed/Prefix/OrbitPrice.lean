module

public import GIReduce.Table.Fixed.Prefix.Orbits

@[expose] public section

/-!
# Uniform charge for all the upper row orbits

The table may have up to the fourth power of the current packet in
rows. Solving every row orbit once per point still leaves enough room
for the final conjunction under the base case of the series estimate.
-/

namespace GI.Tables.Fixed.OrbitSolver

open GI.Faithful GI.Tables.Fixed.Cost GI.Tables.PrimitiveCost

variable {G H : Type} [Group G] [Group H] {s d n : ℕ}
    {R : Numbered d s G} {r : Rates} {K : Subgroup H}
    (S : Scope R H) (t : Tables.Input G) (hd : 1 ≤ d) (A : OrbitSolver R r t K)
    (f : Replies R r t)

def Priced :=
  ∀ {m : ℕ} (τ : RightAction H (Fin m)) (h : K ≤ τ.toPerm.ker) (a : Fin m) (z : Cells H m),
    m ≤ t.measure R ^ 4 → SmallCells s z →
      Query.Within (fun q => q.val.measure R) f (A τ h a z) (bill R r t (L R r t ^ 20))

theorem metered (h : Short t A f) (ha : Priced t A f) :
    Metered t f 0 1 (all S t hd A) := by
  intro n ρ hk c hpos hn hc
  let call := one S t A ρ hk c
  let l := List.ofFn ((fill S t A ρ hk c).run f)
  have hs : ∀ z ∈ l, Compact s z := by
    intro z hz
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hz
    rw [at_index]
    exact h _ _ _ _
  have he : l.length = n := List.length_ofFn
  have hi := S.impose_within r t hd l f hs
  rw [he] at hi
  let b := bill R r t (L R r t ^ 20)
  have hu := Collect.within none call f (List.finRange n)
    (size := fun q => q.val.measure R) (b := b)
    (fun i _ => ha _ _ _ _ ((count S ρ i).trans hn) (fun _ _ => hc _ _))
  rw [List.length_finRange] at hu
  have hv := Charges.bind (k := fun a => S.impose r t hd (List.ofFn a)) hu
    (Charges.raise hi le_rfl le_rfl (Nat.pow_le_pow_left (packet R t r 0) 13))
  have h₂ : 2 ≤ L R r t := two R t r 0
  have h₁ : 1 ≤ L R r t := le_trans (by decide) h₂
  have hr := rows R r t hn
  have ho := Size.one (op R t r 0)
  have hp := Size.plus h₂ hr (Size.one h₁)
  have hq := Size.plus h₂ hr (Size.one h₂)
  have hz := Size.plus h₂ (Size.mul (Size.mul hq (gens R r t)) ho)
    (Size.mul hq (bound R t r 0 15))
  have hf := Size.mul hr (le_refl (L R r t ^ 20))
  have hsqr := Nat.pow_le_pow_left hp 2
  rw [← pow_mul] at hsqr
  have hw := Size.mul (Size.mul (Size.mul hr hsqr) (gens R r t)) ho
  have hw' := Size.plus h₂ hw (Size.plus h₂ hf hz)
  have hc' := Size.plus h₂ hf hp
  exact Charges.raise (Charges.charge _ hv)
    ((Size.up h₂ hw' (by decide)).trans (charge_start hpos))
    ((Size.up h₂ hc' (by decide)).trans (charge_start hpos)) le_rfl

end GI.Tables.Fixed.OrbitSolver
