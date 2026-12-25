module

public import GIReduce.Table.Fixed.Represented.Enumeration
public import GIReduce.Table.Fixed.Merge.Order

@[expose] public section

/-!
# Checking all clustered action candidates

Use Schreier stabilizers of the clusters and sift the projected
generators on each cluster. Only their orders are needed. No list of
all elements of a large image or test of the intrinsic abelian order
is involved.
-/

namespace GI.Tables.Fixed.Represented

open GI.Bound

variable {d k c : ℕ} {x : ImageTask d k}

namespace Candidate

variable (y : Candidate x)

def localOrder (j : Fin y.z.m) : ℕ :=
  Image.order (y.z.layer.children j).action (Layer.stabilizerList x.base y.z.outer j)

theorem order_eq (j : Fin y.z.m) :
    y.localOrder j = Nat.card (y.z.layer.children j).action.toPerm.range :=
  Image.order_exact _ _ (Layer.stabilizerList_exact x.base j)

def test (c : ℕ) : Bool :=
  (List.finRange y.z.m).all fun j => decide (y.localOrder j ≤ (Scales.mk d).P ^ c * x.b ^ c)

theorem test_iff : y.test c ↔ y.z.Bounded x.b d c := by
  simp only [test,List.all_eq_true,List.mem_finRange,forall_const,decide_eq_true_eq,order_eq]
  exact ⟨fun h => ⟨y.degree,y.clusters,h⟩,fun h => h.order⟩

def units : ℕ := y.z.m * (y.z.m * (2 * x.gens.length) + (y.z.n + 1))

theorem units_bound : y.units ≤ x.N ^ 6 := by
  have hm := y.degree.trans x.rows
  have hl := y.z.layer.parent_count.trans hm
  have h₂ := le_trans (by decide : 2 ≤ 16) x.min_size
  have hg := x.length.trans (Nat.pow_le_pow_left x.rows 2)
  have he := Size.mul (Size.one hl) (Size.mul (Size.one h₂) hg)
  have hn := Size.add h₂ (Size.one hm) (Size.one (show 1 ≤ x.N by omega))
  exact Size.mul (Size.one hl) (Size.plus h₂ he hn)

end Candidate

namespace Enumeration

variable (E : Enumeration d k c)

def check (x : ImageTask d k) (l : List (Candidate x))
    (h : abelianOrder x.P ≤ x.N ^ (k + 4) ∨ ∃ y ∈ l, y.z.Bounded x.b d c) :
    Decision x c :=
  match he : l.find? (fun y => y.test c) with
  | some y => .represented y.z (y.test_iff.mp (List.find?_some (p := fun y : Candidate x => y.test c) he))
  | none => .serial (h.resolve_right fun ⟨y,hy,hz⟩ =>
      List.find?_eq_none.mp he _ hy (y.test_iff.mpr hz))

def units (l : List (Candidate x)) : ℕ :=
  1 + l.length + (l.map Candidate.units).sum

theorem units_bound (l : List (Candidate x)) (hl : l.length ≤ x.b) : units l ≤ x.N ^ 8 := by
  have h₂ := le_trans (by decide : 2 ≤ 16) x.min_size
  have hn := hl.trans x.rows
  have hs := Query.map_sum_le l Candidate.units (x.N ^ 6) (fun y _ => y.units_bound)
  have ht := Size.add h₂ (Size.one (show 1 ≤ x.N by omega)) (Size.one hn)
  exact Size.plus h₂ ht (hs.trans (Size.mul (Size.one hn) le_rfl))

def fee (r : Rates) (c : ℕ) (l : List (Candidate x)) : ℕ :=
  (Scales.mk d).P ^ c * (units l * x.N ^ (c + r.operation))

def chooser (r : Rates) : Chooser d k c where
  choose x F h :=
    let w := E.build x F h
    (check x w.1 (E.complete x F h), w.2 + fee r c w.1)

def extra (r : Rates) (c : ℕ) : Monomial := ⟨c,8 + (c + r.operation)⟩

def rates (r : Rates) (c : ℕ) : Rates := supplement r (extra r c)

theorem chooser_priced {r : Rates} (hp : E.Priced r) : (E.chooser r).Priced (rates r c) := by
  intro x F h
  have h₂ := le_trans (by decide : 2 ≤ 16) x.min_size
  apply le_trans _ (Monomial.plus_eval r.localPrice.work (extra r c) (Scales.mk d).P_pos h₂)
  apply Nat.add_le_add (hp x F h)
  rw [extra,Monomial.eval,Nat.pow_add]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (units_bound _ (E.length x F h)))

end Enumeration

end GI.Tables.Fixed.Represented
