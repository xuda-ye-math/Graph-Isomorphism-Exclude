module

public import GIReduce.Bound.LogSquared.OneSided.Short

@[expose] public section

/-!
# Composing eligible traces without assumptions on unused replies
-/
noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.OneSided
open GI.Bound GI.Faithful GI.Faithful.Ordinary GI.Tables GI.Tables.Fixed
open GI.Vector.Homogeneous.Terminal
variable {d w u N k s n m : ℕ} {j : Internal d} {c : Rules} {F : Frame j}
    {G L H : Type} [Group G] [Group L] [Group H] {R : Numbered k s G}
    {μ : G →* L}
variable {α β : Type} {r : Rates} {t : Tables.Input G}

theorem done (a : α) : SoundAt d μ (R := R) (r := r) (t := t) (.done a) :=
  fun _ _ _ h => False.elim (List.not_mem_nil h)

theorem charge {a : ℕ} {q : Cmd R r t α} (h : SoundAt d μ q) : SoundAt d μ (.charge a q) := h

theorem bind {q : Cmd R r t α} {next : α → Cmd R r t β} (h : SoundAt d μ q)
    (hn : ∀ f, Valid f q → SoundAt d μ (next (q.run f))) : SoundAt d μ (q.bind next) := by
  intro f hf
  rw [Query.requests_bind,List.forall_mem_append] at hf
  have hq := h f hf.1
  exact (valid_bind f _ _).mpr ⟨hq,hn f hq f hf.2⟩

theorem post {q : Cmd R r t α} {next : α → β} (h : SoundAt d μ q) :
    SoundAt d μ (q.bind fun a => .done (next a)) :=
  bind h fun _ _ => done _

theorem fill {I : Type} [DecidableEq I] {initial : α} {call : I → Cmd R r t α} {l : List I}
    (h : ∀ i, SoundAt d μ (call i)) : SoundAt d μ (Collect.fill initial call l) := by
  intro f hf w hw
  rw [Collect.requests] at hf hw
  obtain ⟨i,hi,hw⟩ := List.mem_flatMap.mp hw
  exact h i f (fun z hz => hf _ (List.mem_flatMap.mpr ⟨i,hi,hz⟩)) w hw



omit [Group H] in
theorem matrix {call : Fin n → Fin n → Cmd R r t (Answer H)}
    (h : ∀ i j, SoundAt d μ (call i j)) : SoundAt d μ (Fixed.matrix call) :=
  post (fill fun ij => h ij.1 ij.2)

theorem gather {S : Scope R H} {call : Fin n → Cmd R r t (Answer H)}
    (h : ∀ i, SoundAt d μ (call i)) : SoundAt d μ (S.gather call) :=
  charge (post (fill h))

end GI.LogSquared.Wide.OneSided
end
