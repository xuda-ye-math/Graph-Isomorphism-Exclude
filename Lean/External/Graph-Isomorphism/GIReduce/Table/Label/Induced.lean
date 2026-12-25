module

public import GIReduce.Table.Label.OrbitPrice

@[expose] public section

/-!
# Tables induced from another action

For each row, solve the table on its orbit. Repeating an orbit is safe
and costs at most the row count. Conjoin the resulting answers in the
original group. An empty row set gives the full group by the empty
conjunction.
-/

namespace GI.Tables.Label.Orbit

open GI.Faithful GI.Tables.Fixed

variable {G H : Type} [Group G] [Group H] {s d n m u k W : ℕ}
    {R : Numbered d s G} {ρ : RightAction H (Fin n)} {σ : RightAction H (Fin m)}
    {p : Layer ρ σ} (S : Scope R H) (r : Rates) (t : Tables.Input G) (hd : 1 ≤ d)
    (τ : RightAction H (Fin k)) (hn : 1 ≤ n) (mode : Policy p u) (hk : ρ.toPerm.ker ≤ τ.toPerm.ker)
    (c : Cells H k) (i : Fin k)

def roster := Roster.orbit τ S.base.gens S.base.generated i

def first : (roster S τ i).Index :=
  ⟨0,List.length_pos_of_mem (Roster.center τ S.base.gens S.base.generated i)⟩

def cells : Cells H (roster S τ i).points.length :=
  fun x y => c ((roster S τ i).atRow x) ((roster S τ i).atRow y)

def one : Cmd R r t (Answer H) :=
  transitive S r t hd (roster S τ i).action (first S τ i) hn mode
    (hk.trans (kernel_roster τ _)) (cells S τ c i)

def all := Collect.fill none (one S r t hd τ hn mode hk c) (List.finRange k)

def solve : Cmd R r t (Answer H) :=
  .charge ((k + 1) ^ 3 * (s ^ 2 + 1) * t.measure R ^ r.operation)
    ((all S r t hd τ hn mode hk c).bind fun a => S.impose r t hd (List.ofFn a))

variable (f : Replies R r t)

theorem one_exact (hc : Compatible τ (entries c)) (hv : Valid f (one S r t hd τ hn mode hk c i)) :
    Exact ((one S r t hd τ hn mode hk c i).run f)
      {g | ∀ x ∈ (roster S τ i).points, g ∈ entries c x (τ.act x g)} := by
  have he := transitive_exact S r t hd (roster S τ i).action (first S τ i) hn mode
    (hk.trans (kernel_roster τ _)) (cells S τ c i) f (Roster.transitive _ _ _ _ _)
    ((roster S τ i).compatible hc) hv
  exact Eq.trans he (Set.ext fun g => (roster S τ i).restrict_iff (entries c) g)

theorem all_exact (hc : Compatible τ (entries c)) (hv : Valid f (all S r t hd τ hn mode hk c)) :
    Listed.all (List.ofFn ((all S r t hd τ hn mode hk c).run f)) = Matches τ (entries c) := by
  rw [Valid,all,Collect.requests] at hv
  let a := (all S r t hd τ hn mode hk c).run f
  have he (i : Fin k) : Exact (a i)
      {g | ∀ x ∈ (roster S τ i).points, g ∈ entries c x (τ.act x g)} := by
    rw [show a i = _ from Collect.at_index none (one S r t hd τ hn mode hk c) f _
      (List.mem_finRange i)]
    exact one_exact S r t hd τ hn mode hk c i f hc fun q hq =>
      hv q (List.mem_flatMap.mpr ⟨i,List.mem_finRange i,hq⟩)
  ext g
  constructor
  · intro h i
    have hg := h (a i) (List.mem_ofFn.mpr ⟨i,rfl⟩)
    rw [show _ = _ from he i] at hg
    exact hg _ (Roster.center _ _ _ _)
  · intro h z hz
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hz
    change g ∈ (GeneratorCoset.interpret (a i)).solutions
    rw [show _ = _ from he i]
    exact fun x _ => h x

theorem solve_exact (hc : Compatible τ (entries c)) (hv : Valid f (solve S r t hd τ hn mode hk c)) :
    Exact ((solve S r t hd τ hn mode hk c).run f) (Matches τ (entries c)) := by
  rw [Valid,solve,Query.requests] at hv
  have hb := (valid_bind f _ _).mp hv
  rw [solve,Query.run,Query.run_bind,← all_exact S r t hd τ hn mode hk c f hc hb.1]
  exact S.impose_exact _ _ _ _ _ hb.2

theorem solve_compact : Compact s ((solve S r t hd τ hn mode hk c).run f) := by
  rw [solve,Query.run,Query.run_bind]
  exact S.impose_compact _ _ _ _ _

end GI.Tables.Label.Orbit
