module

public import GIReduce.Bound.LogSquared.OneSided.Eligible

@[expose] public section

/-!
# Only valid prefixes need the one-sided correctness guarantee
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

def SoundAt (d : ℕ) (μ : G →* L) (p : Cmd R r t α) :=
  ∀ f : Replies R r t, (∀ q ∈ p.requests f, Eligible d μ q.val → q.val.Good s (f q)) →
    Valid f p

variable {C : Base d (width d w) μ} (hr : Room F c w C N (width d w))
    (hu : Gate.Cap j N u) (fee : ℕ) (p : Cmd R r t α) (f : Inputs F c w u)

def relay : Dialogue F c w u α := p.substitute fun q : r.Request R t => send hr hu R fee q.val

def replies (R : Numbered k s G) (r : Rates) (t : Tables.Input G) : Replies R r t :=
  Query.induced (fun q : r.Request R t => send hr hu R fee q.val) f

theorem checked (hp : SoundAt d μ p) (ok : Checks f (relay hr hu fee p)) :
    Valid (replies hr hu fee f R r t) p := by
  apply hp
  intro q hq he
  refine send_exact hr hu R fee q.val f he ?_
  rw [Checks,relay,Query.requests_substitute] at ok
  exact fun i hi => ok i (List.mem_flatMap.mpr ⟨q,hq,hi⟩)

theorem trace :
    let g := replies hr hu fee f R r t
    ((relay hr hu fee p).requests f).length ≤ (p.requests g).length ∧
    (relay hr hu fee p).localCost f = p.localCost g + (p.requests g).length*fee := by
  unfold relay
  rw [Query.requests_substitute,Query.localCost_substitute]
  dsimp only [replies]
  generalize p.requests (Query.induced (fun q : r.Request R t => send hr hu R fee q.val) f) = qs
  constructor
  · rw [List.length_flatMap]
    induction qs with
    | nil => exact le_rfl
    | cons q qs ih =>
      rw [List.map_cons,List.sum_cons,List.length_cons,Nat.add_comm]
      exact Nat.add_le_add ih (send_cost hr hu R fee _ f).2
  simp [show ∀ q : Question k G, (send hr hu R fee q).localCost f = fee from
    fun q => (send_cost hr hu R fee q f).1]

end GI.LogSquared.Wide.OneSided
end
