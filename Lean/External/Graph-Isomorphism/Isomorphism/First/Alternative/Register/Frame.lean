module

public import Isomorphism.First.Alternative.Register.Slot
public import GIReduce.Bound.Ordinary.Canonical.Restore

@[expose] public section

/-!
# Matching the finite register of the ordinary solver

The paired list consists of the isolated kernel generators followed
by the original denominator list in its input order. Both initial
frames have pointwise coordinate lifts. The paired lifting procedure
recovers those same representatives in both cases.
-/

namespace GI.RAM.FrameTable

open GI.Faithful GI.Faithful.Ordinary GI.Service Window

variable {n m : ℕ}

def Represents (o : Fin n → Fin m) (a : Fin m) (ps rs : List (RAM.Window.Table n))
    (l : List (RAM.Window.Table n × RAM.Window.Table n)) : Prop :=
  ∃ gs zs, List.Forall₂ (Record o a true) ps gs ∧
    List.Forall₂ (Record o a false) rs zs ∧ l = gs ++ zs

theorem represents_run {o : Fin n → Fin m} {a : Fin m} {ps rs : List (RAM.Window.Table n)}
    {l : List (RAM.Window.Table n × RAM.Window.Table n)} {N : ℕ} {s : State}
    (h : Represents o a ps rs l) (hr : Room o a N s) (w : Bits)
    (hp : s.reg 0 = packet ps rs ++ w) (hw : (s.reg 0).length ≤ N)
    (h₁₂ : s.reg 12 = []) (h₁₃ : s.reg 13 = []) (h₁₄ : s.reg 14 = []) :
    RunsTo slot s ((s.set 0 w).set 1 (wire l)) (510*N^3) := by
  obtain ⟨gs,zs,hg,hz,rfl⟩ := h
  exact slot_run hr hg hz w hp hw h₁₂ h₁₃ h₁₄

variable {d : ℕ} {j : Internal d} (F : Frame j)

def Pointwise : Prop :=
  ∀ a : Fin F.m, ∀ g : F.kernel, Clips F.owner a g.val.val (F.lift a g).val.val

def roots := F.generators.map j.cover.group.subtype
def relations (j : Internal d) := j.cover.relations.map j.cover.group.subtype

def lookupList (a : Fin F.m) : List (RAM.Window.Table j.degree × RAM.Window.Table j.degree) :=
  (F.register.entries a).map fun z => (z.1.val.val,z.2.val.val)

theorem roots_eq : roots F = F.roots.map (fun g => g.val.val) := by
  rw [roots, Frame.roots, fullList]
  exact (congrArg (List.map j.cover.group.subtype)
    (liftList_map F.kernel F.generators F.generated.le)).symm.trans (List.map_map ..)

theorem relations_eq : relations j = F.rels.map (fun g => g.val.val) := by
  rw [relations, Frame.rels, fullList, List.map_map]
  exact (congrArg (List.map j.cover.group.subtype)
    (liftList_map _ _ j.cover.denominator_generated.le)).symm.trans (List.map_map ..)

theorem lookup_eq (a : Fin F.m) :
    lookupList F a = (F.roots.map fun g => ((F.lift a g).val.val,g.val.val)) ++
      (F.rels.map fun g => (g.val.val,(1 : RAM.Window.Table j.degree))) := by
  simp only [lookupList, Frame.register, Frame.lookup, Frame.pairs, Frame.registered,
    productGenerators, List.map_nil, List.nil_append, List.map_append, List.map_map]
  rfl

theorem represents (h : Pointwise F) (a : Fin F.m) :
    Represents F.owner a (roots F) (relations j) (lookupList F a) := by
  rw [roots_eq F,relations_eq F,lookup_eq F]
  refine ⟨_,_,?_,?_,rfl⟩
  · induction F.roots with
    | nil => exact .nil
    | cons g gs ih => exact .cons (.root (h a g)) ih
  · induction F.rels with
    | nil => exact .nil
    | cons g gs ih => exact .cons (.relation _) ih

theorem whole_pointwise (j : Internal d) : Pointwise (whole j) := by
  intro a g z
  have he : (whole j).owner z = a := @Subsingleton.elim (Fin 1) _ ((whole j).owner z) a
  rw [ite_eq_left he]
  rfl

variable {x : Faithful.Input d} {p : Bound.Monomial} (t : Terminal x p)

theorem terminal_pointwise : Pointwise t.frame :=
  fun a g z => t.focus_apply a g z

theorem terminal_register_lift (a : Fin t.frame.m) (g : t.frame.kernel) :
    t.frame.register.lift a g = t.frame.lift a g :=
  Subtype.ext (t.inj (t.frame.register.congruent a g))

theorem terminal_normalized : t.frame.normalized = t.frame :=
  t.frame.install_eq_of_lift _ (terminal_register_lift t)

end GI.RAM.FrameTable
