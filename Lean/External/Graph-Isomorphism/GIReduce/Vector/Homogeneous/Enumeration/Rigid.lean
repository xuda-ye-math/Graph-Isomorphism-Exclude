module

public import GIReduce.Vector.Homogeneous.Enumeration.Diagonal
public import GIReduce.Vector.Homogeneous.Quartic.Terminal.Table.Prepare
public import GIReduce.Table.Fixed.Merge.Short

@[expose] public section

/-!
# Diagonal requests on a subgroup

A full table cell remains full after rebasing to an ambient group
containing the hidden kernel. The transporter on the right uses a
single common base, and the child action ignores each invisible element.
-/

namespace GI.Vector.Homogeneous.Terminal.Diagonal

open GI.Faithful GI.Tables GI.Tables.Fixed

variable {G H L T : Type} [Group G] [Group H] [Group L] [Group T] {q k s m n : ℕ}
    {R : Numbered k s G} {μ : H →* L} {ν : G →* T}

theorem Rigid.push {a b : GeneratorCoset (Block H q)} (h : Rigid μ a b) (ι : H →* G)
    (hi : ν.ker ≤ ι.range) (hk : ∀ x, ι x ∈ ν.ker → x ∈ μ.ker) :
    Rigid ν (a.project (Wreath.map (Fin q) ι)) (b.project (Wreath.map (Fin q) ι)) := by
  constructor
  · rw [GeneratorCoset.project_correct]
    rintro _ y ⟨x,hx,rfl⟩ hy
    obtain ⟨hb,ho⟩ := (Wreath.map_kernel _ _).mp hy
    choose g hg using fun i => hi (hb i)
    let t : Block H q := ⟨g,y.outer⟩
    have ht : t ∈ (Wreath.map (Fin q) μ).ker :=
      (Wreath.map_kernel _ _).mpr ⟨fun i => hk _ ((hg i).symm ▸ hb i),ho⟩
    exact ⟨t*x,h.full hx ht,by rw [map_mul,show Wreath.map (Fin q) ι t = y from
      Wreath.ext (funext hg) rfl]⟩
  · rw [GeneratorCoset.project_correct]
    rintro _ ⟨x,hx,rfl⟩
    exact fun i j => congrArg ι (h.shared hx i j)
  rw [GeneratorCoset.project_correct]
  rintro g hg _ ⟨x,hx,rfl⟩
  obtain ⟨u,rfl⟩ := hi hg
  refine ⟨_,h.stable u (hk u hg) x hx,?_⟩
  rw [map_mul]
  rfl

def Ready (ν : G →* T) (w : Question k G) : Prop :=
  Rigid (ν.prodMap (MonoidHom.id w.extra.group)) w.problem.left w.problem.right

theorem over {w : WreathRequest k H} (h : Rigid μ w.left w.right) : Ready μ w.overBase := by
  refine h.push (MonoidHom.inl H (noExtra k).group) ?_ ?_
  · intro x hx
    exact ⟨x.1,Prod.ext rfl (congrArg (@Prod.snd L (noExtra k).group) (MonoidHom.mem_ker.mp hx)).symm⟩
  exact fun _ hx => MonoidHom.mem_ker.mpr (congrArg Prod.fst (MonoidHom.mem_ker.mp hx))

theorem Ready.rebase (S : Scope R H) (hi : ν.ker ≤ S.embed.range) {w : Question k H}
    (h : Ready (ν.comp S.embed) w) : Ready ν (S.rebase w) := by
  refine Rigid.push h (S.embed.prodMap (MonoidHom.id w.extra.group)) ?_ (fun _ hx => hx)
  intro x hx
  obtain ⟨y,hy⟩ := hi (MonoidHom.mem_ker.mpr (congrArg Prod.fst (MonoidHom.mem_ker.mp hx)))
  exact ⟨(y,x.2),Prod.ext hy rfl⟩

variable {ρ : RightAction H (Fin n)} {σ : RightAction H (Fin m)}
    (B : Numbered k s H) (p : Layer ρ σ) (a : Fin m)
    (c : Cells H n) (u : H) (hd : (p.children a).points.length ≤ k)
    (z : (p.grid a c u).Assignment)

theorem request (hf : μ.ker ≤ ρ.toPerm.ker) (hc : Rectangle (entries c))
    (hv : Row.Rows μ.ker c) : Ready μ (p.request B a c u hd z).overBase := by
  apply over
  change Rigid μ z.coset (p.right B a u)
  constructor
  · rw [p.left_exact a c u z hc]
    intro x y hx hy i
    obtain ⟨hb,ho⟩ := (Wreath.map_kernel _ _).mp hy
    rw [Wreath.mul_base,Wreath.mul_outer,ho,one_mul,inv_one,Equiv.Perm.one_apply]
    exact hv _ _ (hx i) (hb i)
  · rw [p.right_exact]
    exact p.track_shared _ _
  rw [p.right_exact]
  rintro g hg _ ⟨v,rfl⟩
  let t : σ.stabilizer a := ⟨g,(σ.ker_iff_fixed _).mp (Row.parent_fixed p hf hg) a⟩
  have he : p.copy a t = (⟨fun _ => g,1⟩ : p.Local a) :=
    Wreath.ext rfl (MonoidHom.mem_ker.mp (Row.child_fixed p a hf (show t ∈
      μ.ker.comap (σ.stabilizer a).subtype from hg)))
  exact ⟨t*v,by rw [map_mul,he,mul_assoc]⟩

end GI.Vector.Homogeneous.Terminal.Diagonal
