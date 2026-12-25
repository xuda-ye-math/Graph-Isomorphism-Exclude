module

public import GIReduce.Vector.Homogeneous.Enumeration.Rigid

@[expose] public section

/-!
# Sound traces for mixed hidden-kernel tables

The raw table uses the cover's class parameter. Its visible requests
have at most d blocks and no auxiliary letters. Single-block requests
need no decoding. At all other requests the diagonal decoder restores
the original intersection whenever the operands satisfy its hypotheses.
-/

namespace GI.Vector.Homogeneous.Terminal

open GI.Faithful GI.Tables GI.Tables.Fixed GI.Tables.Fixed.Quartic

variable {G H L α β : Type} [Group G] [Group H] [Group L] {k s n m d : ℕ}
    {R : Numbered k s G} {μ : G →* L} {r : Rates} {t : Tables.Input G}

def Fits (d : ℕ) (w : Question k G) : Prop :=
  w.problem.q ≤ d ∧ w.extra.degree = 0

def Accepted (d s : ℕ) (μ : G →* L) (w : Question k G) (z : w.Reply) : Prop :=
  Fits d w → (w.problem.q = 1 → Projected s μ w z) ∧
    (Diagonal.Ready μ w → w.Good s z)

def Guarded (d : ℕ) (μ : G →* L) (q : Cmd R r t α) : Prop :=
  ∀ f : Replies R r t, (∀ w ∈ q.requests f, Accepted d s μ w.val (f w)) →
    ∀ w ∈ q.requests f, w.val.Good s (f w) ∧ Fits d w.val

namespace Guarded

theorem valid {q : Cmd R r t α} (h : Guarded d μ q) (f : Replies R r t)
    (hf : ∀ w ∈ q.requests f, Accepted d s μ w.val (f w)) : Valid f q :=
  fun w hw => (h f hf w hw).1

theorem pairs {q : Cmd R r t α} (hd : 1 ≤ d) (h : OnlyPairs q) (hs : Safe μ q) :
    Guarded d μ q := by
  intro f hf
  have he (w) (hw : w ∈ q.requests f) : Fits d w.val ∧ w.val.problem.q = 1 := by
    obtain ⟨hk,a,b,H⟩ := h f w hw
    rw [H]
    exact ⟨⟨hd,rfl⟩,rfl⟩
  have hg := hs f fun w hw => (hf w hw (he w hw).1).1 (he w hw).2
  exact fun w hw => ⟨hg w hw,(he w hw).1⟩

theorem done (a : α) : Guarded d μ (R := R) (r := r) (t := t) (.done a) :=
  fun _ _ _ h => False.elim (List.not_mem_nil h)

theorem charge {a : ℕ} {q : Cmd R r t α} (h : Guarded d μ q) :
    Guarded d μ (.charge a q) := h

theorem bind {q : Cmd R r t α} {next : α → Cmd R r t β} (h : Guarded d μ q)
    (hn : ∀ f, Valid f q → Guarded d μ (next (q.run f))) : Guarded d μ (q.bind next) := by
  intro f hf
  rw [Query.requests_bind,List.forall_mem_append] at hf ⊢
  exact ⟨h f hf.1,hn f (h.valid f hf.1) f hf.2⟩

theorem post {q : Cmd R r t α} {next : α → β} (h : Guarded d μ q) :
    Guarded d μ (q.bind fun a => .done (next a)) :=
  h.bind fun _ _ => done _

theorem fill {I : Type} [DecidableEq I] {initial : α} {call : I → Cmd R r t α} {l : List I}
    (h : ∀ i, Guarded d μ (call i)) : Guarded d μ (Collect.fill initial call l) := by
  intro f hf w hw
  rw [Collect.requests] at hf hw
  obtain ⟨i,hi,hw⟩ := List.mem_flatMap.mp hw
  exact h i f (fun z hz => hf _ (List.mem_flatMap.mpr ⟨i,hi,hz⟩)) w hw

omit [Group H] in
theorem matrix {call : Fin n → Fin n → Cmd R r t (Answer H)}
    (h : ∀ i j, Guarded d μ (call i j)) : Guarded d μ (Fixed.matrix call) :=
  post (fill fun ij => h ij.1 ij.2)

theorem gather {S : Scope R H} {call : Fin n → Cmd R r t (Answer H)}
    (h : ∀ i, Guarded d μ (call i)) : Guarded d μ (S.gather call) :=
  charge (post (fill h))

theorem impose (S : Scope R H) (hd : 1 ≤ d) (hk : 1 ≤ k) (r : Rates) (t : Tables.Input G)
    (hi : μ.ker ≤ S.embed.range) (l : List (Answer H))
    (h : ∀ a ∈ l, Stable (μ.ker.comap S.embed) (GeneratorCoset.interpret a).solutions) :
    Guarded d μ (S.impose r t hk l) :=
  pairs hd (OnlyPairs.impose _ _ _ _ _) (Safe.impose S hk r t hi l h)

variable {ρ : RightAction H (Fin n)} {σ : RightAction H (Fin m)}
    (S : Scope R H) (r : Rates) (t : Tables.Input G) (p : Layer ρ σ) (a : Fin m)
    (c : Cells H n) (u : H) (hk : (p.children a).points.length ≤ k)
    (hd : (p.children a).points.length ≤ d) (hi : μ.ker ≤ S.embed.range)
    (hf : μ.ker.comap S.embed ≤ ρ.toPerm.ker) (hc : Rectangle (entries c))
    (hv : Row.Rows (μ.ker.comap S.embed) c)

include hd hi hf hc hv in
theorem short : Guarded d μ (S.short r t p a c u hk) := by
  apply charge
  split
  · exact done _
  rename_i he
  intro f h w hw
  obtain rfl := List.mem_singleton.mp hw
  have hfit : Fits d (S.shortRequest r t p a c u hk ((p.grid a c u).success he)).val := ⟨hd,rfl⟩
  refine ⟨(h _ List.mem_cons_self hfit).2 ?_,hfit⟩
  exact Diagonal.Ready.rebase S hi (Diagonal.request (μ := μ.comp S.embed)
    S.base p a c u hk _ hf hc hv)

end Guarded

def Row.GuardedSolver (d : ℕ) (μ : G →* L) (S : Scope R H) {B : Subgroup H}
    (next : Solver R r t B) : Prop :=
  ∀ {m : ℕ} (τ : RightAction H (Fin m)) (h : B ≤ τ.toPerm.ker) (c : Cells H m),
    Compatible τ (entries c) → Row.Rows (μ.ker.comap S.embed) c → Guarded d μ (next τ h c)

end GI.Vector.Homogeneous.Terminal
