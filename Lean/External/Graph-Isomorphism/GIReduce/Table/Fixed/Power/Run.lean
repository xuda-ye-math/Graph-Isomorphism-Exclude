module

public import GIReduce.Table.Fixed.Power.Resize

@[expose] public section

/-!
# Fixed-series execution with a variable abelian exponent

The local chain solver may be run after prefixing identities. Its
stabilizer embedding and generators stay unchanged. Only the internal
accounting parameter uses the enlarged presentation. The extra charge
for preparing the presentation is explicit.
-/

namespace GI.Tables.Fixed.Power

open GI.Faithful GI.Bound GI.Tables.Fixed.Cost

variable {G H : Type} [Group G] [Group H] {s d n : ℕ}
    {R : Numbered d s G} {r : Rates} (S : Scope R H) (t : Tables.Input G) (e : ℕ)
    (hd : 1 ≤ d) (M : Merge r d) {K : Subgroup H} (D : Chain H s K)

def scope : Scope (presentation R t e) H where
  embed := S.embed
  back := S.back
  inverse := S.inverse
  gens := S.gens
  generated := S.generated

theorem narrow_mono {a b : ℕ} (h : D.narrow a) (hab : a ≤ b) : D.narrow b := by
  induction D with
  | top => trivial
  | step A tail ih =>
    rw [Chain.narrow] at h ⊢
    refine ⟨fun hf => ?_,ih h.2⟩
    obtain ⟨T,inst,hs,hp,k,hk,he,iso⟩ := h.1 hf
    exact ⟨T,inst,hs,hp,k,hk,he.trans (Nat.mul_le_mul_left _ (Nat.clog_mono_right _ hab)),iso⟩

variable (ρ : RightAction H (Fin n)) (hb : K ≤ ρ.toPerm.ker) (c : Cells H n)

def run : Cmd R (rates r e) t (Answer H) :=
  let R' := presentation R t e
  .charge (t.measure R' ^ 2 * t.measure R ^ r.operation)
    (resize R r t e (size R t e) (D.run (scope S t e) t hd M ρ hb c))

variable (f : Replies R (rates r e) t)

theorem run_correct (hm : M.Correct) (hc : Compatible ρ (entries c))
    (hv : Valid f (run S t e hd M D ρ hb c)) :
    Exact ((run S t e hd M D ρ hb c).run f) (Matches ρ (entries c)) := by
  rw [Valid,run,Query.requests] at hv
  rw [run,Query.run,resize_run]
  exact D.sound _ t hd M _ hm ρ hb c hc (resize_valid _ _ _ _ _ _ _ hv)

theorem run_compact : Compact s ((run S t e hd M D ρ hb c).run f) := by
  rw [run,Query.run,resize_run]
  exact D.compressed _ t hd M _ ρ hb c

end GI.Tables.Fixed.Power
