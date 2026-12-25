module

public import GIReduce.Bound.Quartic.Window.Observer
public import GIReduce.Bound.Window.Actual.Charge

@[expose] public section

/-!
# The actual permutation group and the cost of restoring an intersection

The group supplied to Luks is the image of the generated subgroup of
the product, even when the domain is empty. A fixed power of the Luks
fee also pays for converting the packets and restoring the answer.
-/

namespace GI.Quartic.Window

open GI.Faithful GI.Faithful.Window GI.Tables

variable {d : ℕ} (e : ℕ) (x : Input d)

/-- Pass the group bound through the square action on the two coordinates. -/
theorem task_class : GammaHat d (listGroup (task x).gens) := by
  change GammaHat d (listGroup ((source x).generators.map (action x)))
  rw [listGroup_map]
  exact GammaHat.of_surjective _ ((action x).subgroupMap_surjective _)
    ((Wreath.product_class x.group_class x.group_class).subgroup _)

def solve : x.Reply × ℕ := GI.Faithful.Window.apply algorithm e x

theorem solve_correct : x.Good (solve e x).1 :=
  GI.Faithful.Window.correct algorithm e x correct

/-- Both the serialized data and the observed run fit the same charge
used for the returned intersection. -/
theorem paid :
    x.payload.encode.length + (x.encodeReply (solve e x).1).length ≤ (solve e x).2 ∧
    (task x).setup + (algorithm.run (task x)).2 ≤ (solve e x).2 :=
  ⟨Actual.io_le algorithm e x correct, Actual.setup_le algorithm e x⟩

def costPower (e : ℕ) := 12 * (19 + e) + 1

theorem charge {c B : ℕ} (hp : Luks.PrimBounded (listGroup (task x).gens) c) (hc : 1 ≤ c)
    (hfee : 6640 * ((task x).n + 1) ^ (3 * c + 5) +
      60 * (task x).gens.length * ((task x).n + 1) ^ 2 ≤ B) :
    (solve e x).2 ≤ B ^ costPower e := by
  have hs : (task x).size ≤ B := by
    have hn := Nat.le_self_pow (by omega : 3 * c + 5 ≠ 0) ((task x).n + 1)
    rw [Task.size]
    omega
  have h₂ : 2 ≤ B := (by decide : 2 ≤ 16).trans ((task x).small.trans hs)
  have hm := SmallWork.scan_bound ((task x).small.trans (Nat.le_self_pow (by decide : 12 ≠ 0) _)) e
  rw [← pow_mul] at hm
  exact Size.add h₂ (Size.up h₂ (Size.one ((price _ hp hc).trans hfee)) (by omega))
    (hm.trans (Nat.pow_le_pow_left hs _))

end GI.Quartic.Window
