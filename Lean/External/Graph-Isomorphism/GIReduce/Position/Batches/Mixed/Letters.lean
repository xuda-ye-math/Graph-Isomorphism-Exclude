module

public import GIReduce.Position.Batches.Mixed.Work

@[expose] public section

/-!
# Batches for alternating factors

Take any first ceiling(s / t) positions, where t is the binary length
of the original number s of letters. Keep both parameters fixed while
descending. All request counts include duplicates and failed branches.
-/

noncomputable section

namespace GI.Position.Batches.Mixed

open Module BudgetTest Primitive

def letterSize (s : ℕ) := roundUp s (height s)

def letterRows (s : ℕ) := (2 + height (height s)) * letterSize s + (height s)^2

theorem charge_mono {d s : ℕ} (h : d ≤ s) (t : ℕ) : charge d t ≤ charge s t := by
  have hh := height_mono h
  unfold charge rowLog Splitting.budget
  gcongr

theorem letterPairs {d s : ℕ} (hd : d ≤ s) :
    d.choose (min d (letterSize s)) * (d+1)^height s ≤ 2^letterRows s := by
  have h := choose_min_le (height_pos s) (hd.trans (roundUp_bounds s (height_pos s)).1)
  change d.choose (min d (letterSize s)) ≤ (4 * height s) ^ letterSize s at h
  rw [letterRows,pow_add,pow_mul,pow_add,sq (height s),pow_mul _ (height s)]
  exact Nat.mul_le_mul (h.trans (Nat.pow_le_pow_left
    (Nat.mul_le_mul_left _ (height_bound _).le) _))
    (Nat.pow_le_pow_left ((Nat.add_le_add_right hd _).trans (height_bound _)) _)

def letterExponent (s : ℕ) := exponent (height s) (letterSize s) (letterRows s)
  (charge s (height s))

def letterWork (s : ℕ) := workExponent (height s) (letterSize s) (letterRows s)
  (charge s (height s)) s

theorem letterExponent_le {s : ℕ} (hs : 0 < s) :
    letterExponent s * height s ≤ (alternatingConstant + 1200)*s*height (height s) := by
  let t := height s
  let b := letterSize s
  let L := charge s t
  have h₁ : t ≤ 2*s := by simpa using height_power hs 1
  have h₂ : t^2 ≤ 16*s := height_power hs 2
  have h₃ : t^3 ≤ 512*s := height_power hs 3
  have hb : b*t ≤ 3*s := (roundUp_bounds _ (height_pos _)).2.trans (by omega)
  have hl : t*L ≤ alternatingConstant*s := alternating_price hs le_rfl
  have h' := Nat.mul_le_mul_left (height t) hb
  have hm : 1 ≤ height t := height_pos _
  have h₄ := Nat.mul_le_mul_left (alternatingConstant*s) hm
  have h₅ := Nat.mul_le_mul_left s hm
  change (2*((2+height t)*b+t^2)+(6*(b+t)+L)+1)*t ≤ (alternatingConstant+1200)*s*height t
  nlinarith only [h₁,h₂,h₃,hb,hl,h',h₄,h₅]

theorem letterTotal_le {s : ℕ} (hs : 0 < s) :
    letterExponent s * height s + letterWork s ≤
      (2*alternatingConstant + 2700)*s*height (height s) := by
  let t := height s
  let b := letterSize s
  have h₁ : t ≤ 2*s := by simpa using height_power hs 1
  have h₂ : t^2 ≤ 16*s := height_power hs 2
  have hb : b*t ≤ 3*s := (roundUp_bounds _ (height_pos _)).2.trans (by omega)
  have hm := Nat.le_mul_of_pos_right s (height_pos t)
  have hl := Nat.le_mul_of_pos_right (letterExponent s) (height_pos s)
  change letterExponent s*t+(letterExponent s+2*t*(b+t)+245*s+10) ≤ _
  nlinarith only [hs,h₁,h₂,hb,hm,hl,letterExponent_le hs]

namespace Recipe

universe u v w
variable {G P : Type} {ι : Type v} {F : Type w}
  [Group G] [DecidableEq ι] [Field F] [Fintype P] [DecidableEq P] [DecidableEq F]

def letters (s : ℕ) : Recipe.{u} G ι P F (height s) := ordinary (letterSize s)

variable {s : ℕ}

theorem letters_profile :
    (letters s : Recipe.{u} G ι P F _).Profile (fun z => z.val.degree ≤ s)
      (letterSize s) (letterRows s) (charge s (height s)) where
  count z hz := (z.val.batches_count (letterSize s)).trans (letterPairs hz)
  rows z hz B hB := by
    obtain ⟨h₁,h₂⟩ := z.val.batches_size (letterSize s) B hB
    exact ⟨h₁,h₂,charge_mono ((Finset.card_le_univ B).trans hz) _⟩

variable [DecidableEq G] [Finite G] [Finite F] (ops : Operations.{u} P F)
  {c k : ℕ} [Fact c.Prime] [Algebra (ZMod c) F] (e : Basis (Fin k) (ZMod c) F)
  (z : BoundedNode.{u} G ι P F (height s))

theorem letters_inherit :
    (letters s : Recipe.{u} G ι P F _).Inherited ops e (height_pos _) (fun z => z.val.degree ≤ s) :=
  fun z hz w hw => ((letters s).smaller_degree ops e (height_pos _) z w hw).le.trans hz

theorem letters_nodes (hs : 0 < s) (hz : z.val.degree ≤ s) :
    (letters s).nodes ops e (height_pos _) z ≤
      2^((alternatingConstant + 1200)*s*height (height s)) :=
  ((letters s).node_exponent ops e (height_pos _) z letters_profile (letters_inherit ops e)
    hz (height s) (hz.trans (roundUp_bounds s (height_pos s)).1)).trans
    (Nat.pow_le_pow_right (by decide) (letterExponent_le hs))

theorem letters_work (hs : 0 < s) (hz : z.val.degree ≤ s) :
    (letters s).total ops e (height_pos _) ((letters s).work ops e (height_pos _)) z ≤
      2^((2*alternatingConstant + 2700)*s*height (height s)) :=
  ((letters s).total_work ops e (height_pos _) z letters_profile (letters_inherit ops e)
    (fun _ h => h) hz (height s) (hz.trans (roundUp_bounds s (height_pos s)).1)).trans
    (Nat.pow_le_pow_right (by decide) (letterTotal_le hs))

end Recipe

end GI.Position.Batches.Mixed
