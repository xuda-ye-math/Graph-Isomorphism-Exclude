module

public import GIReduce.Vector.Homogeneous.Enumeration.Guarded
public import GIReduce.Vector.Homogeneous.Enumeration.Provider
public import GIReduce.Vector.Homogeneous.Quartic.Terminal.Lift.Reply

@[expose] public section

/-!
# Dispatching visible wreath questions

Single-block replies pass back unchanged. On larger questions the
decoder copies the base of each returned generator one position at a
time and recompresses the resulting list in the wreath action.
A size guard keeps the transformation bounded on malformed replies.
-/

namespace GI.Vector.Homogeneous.Terminal.Translate.Enumeration

open GI.Faithful GI.Tables GI.Tables.Fixed GI.Bound

variable {G L α : Type} [Group G] [Group L] {k s n d : ℕ}
    {R : Numbered k s G} {μ : G →* L} {r r' : Rates} {t : Tables.Input G}

def trim (s : ℕ) (w : Question k G) (z : w.Reply) : w.Reply :=
  z.map fun a => ⟨a.generators.take (Lift.width s w ^ 2),a.rep⟩

theorem trim_eq (w : Question k G) (z : w.Reply) (hz : Projected s μ w z) :
    trim s w z = z := by
  cases z with
  | none => rfl
  | some a => simp only [trim,Lift.width,Option.map_some,List.take_of_length_le (hz.2 a rfl)]

def read (R : Numbered k s G) (w : Question k G) (z : w.Reply) : w.Reply :=
  if w.problem.q = 1 then z
  else shrink (w.problem.group (addAuxiliary R w.extra))
    ((trim s w z).map (Diagonal.recover ⟨0,w.problem.positive⟩))

theorem accepted (w : Question k G) (z : w.Reply) (hz : Projected s μ w z) :
    Accepted d s μ w (read R w z) := by
  intro _
  unfold read
  split
  · rename_i h
    refine ⟨fun _ => hz,fun hr => ⟨?_,hz.2⟩⟩
    rw [hz.1]
    rw [GeneratorCoset.project_correct,GeneratorCoset.project_correct]
    apply Set.Subset.antisymm
    · intro x hx
      have hh : Subsingleton (Fin w.problem.q) := by rw [h]; infer_instance
      have hs : x ∈ shared (G × w.extra.group) (Fin w.problem.q) :=
        fun i j => congrArg x.base (Subsingleton.elim _ _)
      have he := Diagonal.Rigid.copies hr x (by
        rw [GeneratorCoset.project_correct,GeneratorCoset.project_correct]
        exact hx) ⟨0,w.problem.positive⟩
      rwa [Diagonal.copy_fixed _ hs] at he
    exact fun x hx => ⟨⟨x,hx.1,rfl⟩,⟨x,hx.2,rfl⟩⟩
  rename_i h
  refine ⟨fun e => False.elim (h e),fun hr => ⟨?_,shrink_compact _ _⟩⟩
  rw [trim_eq w z hz]
  exact (shrink_exact _ _).trans (Diagonal.Rigid.recover_exact hr _ z hz.1)

def fee (r : Rates) := 16 + 2 * r.operation

def convert (w : r'.Request R t) : Dialogue d r n G k w.val.Reply :=
  if h : w.val.problem.q ≤ d ∧ w.val.extra.degree = 0 then
    .charge (w.val.measure R ^ fee r) (.ask (single w.val h) fun z => .done (read R w.val z))
  else .done none

variable (q : Cmd R r' t α) (f : ∀ w : Call d r n G k, w.val.Reply)

def apply : Dialogue d r n G k α := q.substitute convert

theorem plain : Terminal.Enumeration.NoExtra (apply (d := d) (r := r) (n := n) q) := by
  intro g w hw
  rw [apply,Query.requests_substitute] at hw
  obtain ⟨v,_,hw⟩ := List.mem_flatMap.mp hw
  unfold convert at hw
  split at hw
  · rename_i h
    obtain rfl := List.mem_singleton.mp hw
    exact h.2
  exact False.elim (List.not_mem_nil hw)

theorem exact (hs : Guarded d μ q)
    (hf : ∀ w ∈ (apply q).requests f, Projected s μ w.val (f w)) :
    ∀ v ∈ q.requests (Query.induced convert f),
      v.val.Good s (Query.induced convert f v) ∧ Fits d v.val := by
  apply hs
  intro v hv h
  unfold Fits at h
  rw [apply,Query.requests_substitute] at hf
  have hh : single v.val h ∈ (convert v).requests f := by
    rw [convert,dite_eq_left h]
    exact List.mem_cons_self
  have hp := hf _ (List.mem_flatMap.mpr ⟨v,hv,hh⟩)
  have he : Query.induced convert f v = read R v.val (f (single v.val h)) := by
    rw [Query.induced,convert,dite_eq_left h]
    rfl
  rw [he]
  exact accepted (R := R) v.val _ hp h

theorem within {W : ℕ} (h : Query.Within (fun w => w.val.measure R)
    (Query.induced convert f) q ⟨W,W,W⟩) (hW : 2 ≤ W) :
    Query.Within (fun w => w.val.measure R) f (apply q) ⟨W ^ (1 + fee r + 1),W,W⟩ := by
  have hi (w : r'.Request R t) (hw : w.val.measure R ≤ W) :
      Query.Within (fun w => w.val.measure R) f (convert w) ⟨W ^ fee r,1,W⟩ := by
    unfold convert
    split
    · refine ⟨?_,le_rfl,?_⟩
      · rw [Query.localCost,Query.localCost,Query.localCost,Nat.add_zero]
        exact Nat.pow_le_pow_left hw _
      intro v hv
      obtain rfl := List.mem_singleton.mp hv
      exact hw
    exact ⟨Nat.zero_le _,Nat.zero_le _,fun _ h => False.elim (List.not_mem_nil h)⟩
  apply Charges.raise (h.substitute hi)
  · exact Size.add hW (Size.up hW (Size.one (le_refl W)) (Nat.le_add_right _ _))
      (Size.mul (Size.one (le_refl W)) le_rfl)
  · exact (Nat.mul_one W).le
  exact le_rfl

end GI.Vector.Homogeneous.Terminal.Translate.Enumeration
