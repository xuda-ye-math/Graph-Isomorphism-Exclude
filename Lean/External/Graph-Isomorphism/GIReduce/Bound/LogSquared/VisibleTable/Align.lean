module

public import GIReduce.Bound.LogSquared.VisibleTable.Visit

@[expose] public section

/-!
# Aligning a reachable pair without changing the degree parameter
-/
noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.VisibleTable
open GI.Bound GI.Faithful GI.Faithful.Ordinary GI.Tables GI.Tables.Fixed
open GI.Vector.Homogeneous.Terminal GI.LogSquared.Wide.TerminalEntry
variable {d w u N k s n m : ℕ} {j : Internal d} {c : Rules} {F : Frame j}
    {G L H : Type} [Group G] [Group L] [Group H] {R : Numbered k s G}
    {μ : G →* L} {T : Hint d R μ} (D : Scope R H)
    (h : Gateway T F c w u N) (fee : ℕ) (f : Inputs F c w u)
open Series
variable {l : ℕ} {σ : RightAction H (Fin l)} {ρ : RightAction H (Fin n)}
    (p : Layer ρ σ) (call : Fin l → H → Dialogue F c w u (Answer H))
    {meter : Meter} {limit : ℕ} {tab : Table H (Fin n)} {pre : Prop}
    (hc : ∀ a v, Report f meter s limit (call a v) pre (p.table tab a (σ.act a v)))

def align (a b : Fin l) : Dialogue F c w u (Answer H) :=
  .charge fee (match transporter D.base σ a b with
    | none => .done none
    | some z => call a z.rep)

include hc in
theorem align_trace (a b : Fin l) :
    Report f meter s (meter.read fee 0 + limit) (align D fee (σ := σ) call a b) pre (p.table tab a b) := by
  have ht := transporter_exact D.base σ a b
  unfold align
  cases he : transporter D.base σ a b with
  | none =>
    rw [he] at ht
    refine ⟨?_,fun _ e => by contradiction,fun _ _ => ?_⟩
    · rw [Meter.charge,Meter.done,Nat.add_zero]
      exact Nat.le_add_right _ _
    ext g
    exact iff_of_false id (fun hg => show g ∈
      (GeneratorCoset.interpret (none : Answer H)).solutions from ht.symm ▸
        (show g ∈ {x | σ.act a x = b} from ((p.table_iff _ _ _ _).mp hg).1))
  | some z =>
    rw [he] at ht
    have hz : σ.act a z.rep = b := Set.ext_iff.mp ht z.rep |>.mp (mem_rightSet_self _ _)
    have hp := hc a z.rep
    rw [hz] at hp
    exact ⟨(Meter.charge fee f meter _).le.trans (Nat.add_le_add_left hp.1 _),hp.2⟩

end GI.LogSquared.Wide.VisibleTable
end
