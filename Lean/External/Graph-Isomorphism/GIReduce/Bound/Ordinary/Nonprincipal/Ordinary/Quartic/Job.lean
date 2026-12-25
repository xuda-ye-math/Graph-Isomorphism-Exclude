module

public import GIReduce.Bound.Ordinary.Nonprincipal.Ordinary.Quartic.Denominator
public import GIReduce.Bound.Ordinary.Frame
public import GIReduce.Abelian.Preliminary.Cover.Pull
public import GIReduce.Abelian.Preliminary.Cheap

@[expose] public section

/-!
# A compressed ordinary request on the same chart

Always saturate both test cosets. The cheap branch may have a left
subgroup missing part of the invisible subgroup, so after the recursive
call pull the solution back inside the original left coset. Only the
right side needs to contain the denominator.
-/

namespace GI.Abelian.Preliminary.Cover.Chart.Cut

open GI.Service GI.Faithful Subgroup

variable {d n t : ℕ} {H : Subgroup (Perm n)} {Q : Subgroup (Perm t)}
    {I G : Type} [Group G] {C : Chart H Q I n}
    {K : I → Type} [∀ i, Group (K i)] {q : H →* G} {π : G →* Q}
    {e : π.ker ≃* (∀ i, K i)} {N : List H} (h : C.Cut q π e N)
    (B : List H) (hb : listGroup B = ⊤) (hg : GammaHat d G) (z : Test H)

def cover : GI.Cover (Fin n) where
  group := H
  generators := C.view.reduce B
  generated := (C.view.reduce_eq B).trans hb
  denominator := listGroup N
  normal := h.pulled_normal
  relations := C.view.reduce N
  denominator_generated := C.view.reduce_eq _

def shorter (C : Chart H Q I n) (v : GeneratorCoset H) : GeneratorCoset H :=
  ⟨C.view.reduce v.generators,v.rep⟩

theorem short_eq (C : Chart H Q I n) (v : GeneratorCoset H) :
    (shorter C v).solutions = v.solutions := by
  rw [shorter,GeneratorCoset.solutions,C.view.reduce_eq]
  rfl

theorem short_full (C : Chart H Q I n) (v : GeneratorCoset H) :
    listGroup N ≤ listGroup (shorter C (saturate N v)).generators := by
  rw [shorter,C.view.reduce_eq,saturate,listGroup_append]
  exact le_sup_right

def job : Internal d where
  degree := n
  cover := h.cover B hb
  classBound := h.classBound _ (h.cover B hb).ker_project (h.cover B hb).project_surjective hg
  left := shorter C (saturate N z.right)
  right := shorter C (saturate N z.left)
  left_full := short_full C _
  right_full := short_full C _

theorem job_compact : (h.job B hb hg z).Compact := by
  have hh (l : List H) : (C.view.reduce l).length ≤ n^2 := by
    simpa only [Fintype.card_fin] using C.view.reduce_bound l
  exact ⟨hh B,hh N,hh _,hh _⟩

theorem job_length : (h.job B hb hg z).measure ≤ (n+2)^5 :=
  (h.job B hb hg z).compressed_size (h.job_compact B hb hg z)

def recover (N : List H) (z : Test H) (a : Option (GeneratorCoset H)) :=
  filter N z.left H.subtype H.subtype_injective a

theorem job_good (hr : listGroup N ≤ listGroup z.right.generators)
    (a : (h.job B hb hg z).Reply) (ha : (h.job B hb hg z).Good a) :
    z.Correct (recover N z a) := by
  let f := (h.cover B hb).project
  have hv : (question N z.right z.left).Correct a := by
    have h₀ := ha.1
    change _ = (shorter C (saturate N z.right)).solutions ∩
      (shorter C (saturate N z.left)).solutions at h₀
    rw [short_eq,short_eq] at h₀
    exact h₀
  have hn : listGroup N = f.ker := (h.cover B hb).ker_project.symm
  have he : f ⁻¹' (f '' z.right.solutions) = z.right.solutions :=
    (Request.full_iff ⟨[],z.right⟩ f).mpr (hn ▸ hr)
  have hf := filter_exact f N z.right z.left H.subtype H.subtype_injective hn a hv
  exact hf.trans (congrArg (fun X : Set H => z.left.solutions ∩ X) he)

end GI.Abelian.Preliminary.Cover.Chart.Cut
