module

public import GIReduce.Bound.Ordinary.Table.Local.Limits

@[expose] public section

/-!
# Complete table reduction with two projected actions

Only the outgoing requests see the split coordinate actions. The
table procedure, all intermediate entries and its final answer use
the original group. One table question costs at most one short call.
-/

namespace GI.Faithful.Ordinary.Table.Local

open GI.Tables GI.Bound

variable {G : Type} [Group G] {d s : ℕ} {j : Internal d} {F : Frame j}
    {R : Numbered d s G} {S : Split R} {t : Tables.Input G} {c : Rules} {r : Rates}
    (T : Tables.Reduction r d) (h : Limits F c r S t)
    (f : ∀ u : F.Request c, u.val.Reply)

def run : Query (fun u : F.Request c => u.val.Reply) (Tables.Answer G) :=
  (T.expand R t).substitute (convert h)

theorem correct (ht : T.Correct) (hp : T.Priced)
    (hf : ∀ u ∈ (run T h).requests f, u.val.Good (f u)) :
    t.Good s ((run T h).run f) := by
  rw [run, Query.run_substitute]
  apply ht
  intro w hw
  refine convert_correct h w f ((hp R t _).2.2 w hw) ?_
  intro u hu
  apply hf
  rw [run, Query.requests_substitute]
  exact List.mem_flatMap.mpr ⟨w, hw, hu⟩

abbrev price := Table.price

theorem priced (hd : 5 ≤ d) (hp : T.Priced) :
    Query.Within (fun u => u.val.measure) f (run T h)
      ((price r).limits (Scales.mk d) (t.measure R)) := by
  apply Prices.within_substitute (show 2 ≤ d by omega) ((by decide : 2 ≤ 16).trans (t.min_measure R))
    (T.mixed R t hd hp _)
  exact fun w hw => convert_priced h w f hw

theorem calls_le :
    ((run T h).requests f).length ≤ ((T.expand R t).requests (Query.induced (convert h) f)).length := by
  rw [run, Query.requests_substitute]
  apply le_trans (Query.flatMap_length_le _ _ 1 _) (Nat.mul_one _).le
  intro w _
  unfold convert
  split
  · exact le_rfl
  exact Nat.zero_le _

end GI.Faithful.Ordinary.Table.Local
