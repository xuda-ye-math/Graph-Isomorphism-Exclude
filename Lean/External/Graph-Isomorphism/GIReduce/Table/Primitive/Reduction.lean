module

public import GIReduce.Table.Primitive.Hierarchy

@[expose] public section

/-!
# T2 reduced to the large primitive block operation

Build every orbit hierarchy from the supplied generators. Compress each
initial matrix and evaluate it bottom up, then intersect all orbit answers
on the original group. The resulting reduction has the general table
interface with an unchanged auxiliary-domain bound.
-/

namespace GI.Tables.PrimitiveService

open GI.Faithful GI.Tables.PrimitiveCost

variable {G : Type} [Group G] {d s k : ℕ} {r : Rates}
    (M : PrimitiveService r d k) (hd : 1 ≤ d)
    (R : Numbered d s G) (t : Tables.Input G)

def orbitCalls : Orbit.Family r R t := fun i =>
  let n := (t.orbit R i).rows
  .charge ((n ^ 2 * (t.measure R + 1)) * t.measure R ^ r.operation)
    ((t.hierarchy R i).run R t hd M (Forest.orbit_le R t i)
      (Tree.compress R (t.orbit R i).cell))

def program : One.Dialogue r R t :=
  .charge (t.buildUnits R * t.measure R ^ r.operation)
    (Orbit.combine hd (M.orbitCalls hd R t))

def reduction : Reduction (rates r k) d where
  expand := M.program hd

variable (f : ∀ q : r.Request R t, q.val.Reply)

theorem orbit_correct (hm : M.Correct) : Orbit.Correct (M.orbitCalls hd R t) f := by
  intro i h
  let c := (t.orbit R i).cell
  let ρ := (t.orbit R i).action
  let H := t.hierarchy R i
  have hc : Compatible ρ (entries (Tree.compress R c)) := by
    rw [Tree.compress_exact]
    exact (t.orbit R i).compatible
  have he := H.run_exact R t hd M f (Forest.orbit_le R t i) _ hm hc
    (Tree.compress_small R c) h
  rw [Tree.compress_exact] at he
  exact ⟨he, H.run_compact R t hd M f _ _ (Tree.compress_small R c)⟩

theorem reduction_correct (hm : M.Correct) : (M.reduction hd).Correct := by
  intro G _ s R t f h
  exact Orbit.correct hd (M.orbitCalls hd R t) f (M.orbit_correct hd R t f hm) h

def RunsPriced :=
  let L := B R t r k
  ∀ i, let H := t.hierarchy R i
    Query.Within (fun q => q.val.measure R) f
      (H.run R t hd M (Forest.orbit_le R t i) (Tree.compress R (t.orbit R i).cell))
      ⟨H.visits * L ^ 20, H.visits * L ^ 2, L ^ 13⟩

theorem runs_priced (hm : M.Priced) : M.RunsPriced hd R t f :=
  fun i => (t.hierarchy R i).run_within R t hd M f _ _ hm
    (Tree.compress_small R (t.orbit R i).cell)

theorem orbit_priced_of_runs (hm : M.RunsPriced hd R t f) :
    let L := B R t r k
    Orbit.Priced (M.orbitCalls hd R t) f ⟨L ^ 24, L ^ 5, L ^ 13⟩ := by
  let L := B R t r k
  have h₂ : 2 ≤ L := two R t r k
  have ht := t.header R
  have hN : t.measure R ≤ L := packet R t r k
  dsimp only
  intro i
  let n := (t.orbit R i).rows
  let H := t.hierarchy R i
  have hn : n ≤ t.rows := Forest.orbit_le R t i
  have hn' : n ≤ L := by omega
  have hv := le_trans H.visits_le (Nat.pow_le_pow_left hn' _)
  have he := Size.mul (Size.mul (Nat.pow_le_pow_left hn' 2)
    (Size.add h₂ (Size.one hN) (Size.one (by omega : 1 ≤ L)))) (Size.one (op R t r k))
  have hu := Size.add h₂ (Size.up h₂ he (by decide : 2 + (1 + 1) + 1 ≤ 23))
    (Size.mul hv (show L ^ 20 ≤ L ^ 20 from le_rfl))
  have hx := hm i
  exact Charges.raise (Charges.charge _ hx) hu
    (Size.mul hv (show L ^ 2 ≤ L ^ 2 from le_rfl)) le_rfl

theorem orbit_priced (hm : M.Priced) :
    let L := B R t r k
    Orbit.Priced (M.orbitCalls hd R t) f ⟨L ^ 24, L ^ 5, L ^ 13⟩ :=
  M.orbit_priced_of_runs hd R t f (M.runs_priced hd R t f hm)

theorem program_within_of_runs (hm : M.RunsPriced hd R t f) :
    Query.Within (fun q => q.val.measure R) f (M.program hd R t)
      ((rates r k).limits (Scales.mk d) (t.measure R)) := by
  let L := B R t r k
  let N := t.measure R
  have h₂ : 2 ≤ L := two R t r k
  have ht := t.header R
  have hN : t.measure R ≤ L := packet R t r k
  have hn : t.rows ≤ L := by omega
  have h₁ : 1 ≤ L := by omega
  have he := Size.plus h₂ (bound R t r k 16)
    (Size.plus h₂ (show L ^ 24 ≤ L ^ 24 from le_rfl) (bound R t r k 15))
  have hz := Size.plus h₂ (Size.mul (Size.one hN) (Size.one (op R t r k)))
    (Size.mul (Size.one hn) he)
  have hb := Size.mul (le_trans (t.build_bound R) (Nat.pow_le_pow_left hN _))
    (Size.one (op R t r k))
  have hcost : t.buildUnits R * N ^ r.operation +
      (N * N ^ r.operation + t.rows * (N ^ (16 + r.operation) + (L ^ 24 + N ^ (15 + r.operation))))
        ≤ L ^ 29 := Size.plus h₂ hb hz
  have hc : t.rows * (L ^ 5 + 1) ≤ L ^ 7 :=
    Size.mul (Size.one hn) (Size.plus h₂ le_rfl (Size.one h₁))
  have hw := Orbit.within hd _ f (M.orbit_priced_of_runs hd R t f hm)
  rw [final_limits]
  exact Charges.raise (Charges.charge _ hw) hcost hc (max_le le_rfl (Nat.pow_le_pow_left hN _))

theorem program_within (hm : M.Priced) :
    Query.Within (fun q => q.val.measure R) f (M.program hd R t)
      ((rates r k).limits (Scales.mk d) (t.measure R)) :=
  M.program_within_of_runs hd R t f (M.runs_priced hd R t f hm)

theorem reduction_priced (hm : M.Priced) : (M.reduction hd).Priced := by
  intro G _ s R t f
  exact M.program_within hd R t f hm

end GI.Tables.PrimitiveService
