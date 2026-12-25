module

public import GIReduce.Vector.Homogeneous.Quartic.Terminal.Convert

@[expose] public section

/-!
# Adaptive short calls over a quotient

Projected semantics gives a complete preimage whether or not the
input lists include the invisible subgroup. The full-input version
recovers ordinary intersection semantics. Both bounds use the actual
degree d, independently of the class parameter k of the presentation.
-/

namespace GI.Vector.Homogeneous.Terminal

open GI.Faithful GI.Faithful.Ordinary GI.Tables GI.Bound

variable {G L : Type} [Group G] [Group L] {k s d n : ℕ}
    {R : Numbered k s G} {μ : G →* L}
    {j : Internal d} {F : Frame j} {c : Rules} {r : Rates} {H : Hint d R μ}
    {α : Type}
    (h : Limits F c r H n)

def Projected (s : ℕ) (μ : G →* L) (w : Tables.Question k G) (z : w.Reply) : Prop :=
  (GeneratorCoset.interpret z).solutions = (projection μ w) ⁻¹'
    ((w.problem.left.project (projection μ w)).solutions ∩
      (w.problem.right.project (projection μ w)).solutions) ∧
    Compact (w.problem.q + w.problem.q * (s + w.extra.degree)) z

abbrev Dialogue (d : ℕ) (r : Rates) (n : ℕ) (G : Type) [Group G] (k : ℕ) (α : Type) :=
  Query (fun w : Call d r n G k => w.val.Reply) α

variable (q : Dialogue d r n G k α) (f : F.ShortAnswers c)

def run : F.ShortProgram c α := q.substitute (convert h)

theorem convert_projected (w : Call d r n G k)
    (hw : w.val.measure R ≤ r.localPrice.bits.eval (Scales.mk d).P n)
    (hf : ∀ u ∈ (convert h w).requests f, u.val.Good (f u)) :
    Projected s μ w.val ((convert h w).run f) := by
  simp only [convert,dite_eq_left hw] at hf ⊢
  exact ⟨H.recover_preimage w.val w.small _ (hf _ (List.mem_cons_self ..)),
    H.compact w.val w.small _⟩

def Priced (R : Numbered k s G) (q : Dialogue d r n G k α) : Prop :=
  ∀ g, Query.Within (fun w => w.val.measure R) g q (r.mixed.limits (Scales.mk d) n)

def Sound (relation : ∀ w : Call d r n G k, w.val.Reply → Prop)
    (q : Dialogue d r n G k α) (good : α → Prop) : Prop :=
  ∀ g, (∀ w ∈ q.requests g, relation w (g w)) → good (q.run g)

variable {good : α → Prop}

theorem projected (hp : Priced R q)
    (hq : Sound (fun w => Projected s μ w.val) q good)
    (hf : ∀ u ∈ (run h q).requests f, u.val.Good (f u)) :
    good ((run h q).run f) := by
  rw [run,Query.run_substitute]
  apply hq
  intro w hw
  refine convert_projected h f w ((hp _).2.2 w hw) ?_
  intro u hu
  apply hf
  rw [run,Query.requests_substitute]
  exact List.mem_flatMap.mpr ⟨w,hw,hu⟩

theorem correct (hp : Priced R q)
    (hq : Sound (fun w => w.val.Good s) q good)
    (full : ∀ g, ∀ w ∈ q.requests g, Full μ w.val)
    (hf : ∀ u ∈ (run h q).requests f, u.val.Good (f u)) :
    good ((run h q).run f) := by
  rw [run,Query.run_substitute]
  apply hq
  intro w hw
  refine convert_correct h w f ((hp _).2.2 w hw) ?_ (full _ w hw)
  intro u hu
  apply hf
  rw [run,Query.requests_substitute]
  exact List.mem_flatMap.mpr ⟨w,hw,hu⟩

theorem priced (hd : 2 ≤ d) (hn : 2 ≤ n) (hp : Priced R q) :
    Query.Within (fun u => u.val.measure) f (run h q)
      ((Table.price r).limits (Scales.mk d) n) := by
  apply Prices.within_substitute hd hn (hp _)
  exact fun w hw => convert_priced h w f hw

end GI.Vector.Homogeneous.Terminal
