import Rainbow.Ordered
import Rainbow.Witness

/-! A minimum-degree-two set whose vertices have additional triangles. -/
namespace Rainbow.Graph
open Finset Filter
variable {W : Type*} [DecidableEq W] {G : W → W → Prop} {X : Finset W}

private lemma inside_cycle (loop : ∀ x, ¬ G x x)
    {S : Finset W} (sub : S ⊆ X) (ne : S.Nonempty)
    (two : ∀ x ∈ S, ∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧ G x a ∧ G x b) :
    HasCycle G X := by
  classical
  have many : ∀ x ∈ S, 2 ≤ (S.filter (G x)).card := by
    intro x hx
    obtain ⟨a,ha,b,hb,d,ga,gb⟩ := two x hx
    exact one_lt_card.mpr ⟨a,mem_filter.mpr ⟨ha,ga⟩,b,mem_filter.mpr ⟨hb,gb⟩,d⟩
  obtain ⟨l,f,h⟩ := find_cycle loop ne many
  exact ⟨l,f,h.1,h.2.1,h.2.2.1,fun i hi => ⟨sub (h.2.2.2 i hi).1,(h.2.2.2 i hi).2⟩⟩

theorem Decorated.excludes (p : Decorated X G)
    (sym : ∀ x y, G x y → G y x) (loop : ∀ x, ¬ G x x) :
    ¬ OrderedSplit X G := by
  obtain ⟨S,sub,ne,h⟩ := p
  rintro ⟨L,_,fl,fr,peel⟩
  have meet : (S ∩ L).Nonempty := by
    by_contra empty
    have inside : S ⊆ X \ L := fun x hx =>
      mem_sdiff.mpr ⟨sub hx,fun l => empty ⟨x,mem_inter.mpr ⟨hx,l⟩⟩⟩
    exact fr (inside_cycle loop inside ne (fun x hx => (h x hx).1))
  obtain ⟨x,hx,_,cap⟩ := peel _ inter_subset_right meet
  obtain ⟨sx,lx⟩ := mem_inter.mp hx
  obtain ⟨⟨a,ha,b,hb,ab,xa,xb⟩,u,hu,v,hv,uv,xu,xv,e⟩ := h x sx
  have stay : S ⊆ S ∩ L ∪ (X \ L) := by
    intro y hy
    by_cases t : y ∈ L
    · exact mem_union_left _ (mem_inter.mpr ⟨hy,t⟩)
    exact mem_union_right _ (mem_sdiff.mpr ⟨sub hy,t⟩)
  have force (w : W) (hw : w ∈ X \ S) (xw : G x w) : w ∈ L := by
    by_contra out
    have wr : w ∈ X \ L := mem_sdiff.mpr ⟨(mem_sdiff.mp hw).1,out⟩
    rcases (cap a (stay ha) b (stay hb) w (mem_union_right _ wr) xa xb xw).resolve_left ab
      with rfl|rfl
    · exact (mem_sdiff.mp hw).2 ha
    · exact (mem_sdiff.mp hw).2 hb
  have xu' : x ≠ u := fun h => loop _ (h ▸ xu)
  have xv' : x ≠ v := fun h => loop _ (h ▸ xv)
  apply fl
  apply inside_cycle loop (show ({x,u,v} : Finset W) ⊆ L from
    insert_subset lx (insert_subset (force _ hu xu) (singleton_subset_iff.mpr (force _ hv xv))))
    ⟨x,by simp⟩
  intro y hy
  simp only [mem_insert,mem_singleton] at hy
  rcases hy with rfl|rfl|rfl
  · exact ⟨u,by simp,v,by simp,uv,xu,xv⟩
  · exact ⟨x,by simp,v,by simp,xv',sym _ _ xu,e⟩
  · exact ⟨x,by simp,u,by simp,xu',sym _ _ xv,sym _ _ e⟩

theorem decorated_threshold (sym : ∀ x y, G x y → G y x) (loop : ∀ x, ¬ G x x)
    (p : Decorated X G) :
    ∃ D : ℕ, 0 < D ∧ ∀ᶠ k : ℕ in atTop, ∃ N : ℕ,
      IsLeast {n | Universal X G k n} N ∧ k ≤ D*N ∧ N ≤ 2*k-1 :=
  ordered_threshold sym loop (p.excludes sym loop)

end Rainbow.Graph

namespace Rainbow.Graph.Example
open Filter

theorem strict (t : ℕ) : Split (X t) (G t) ∧ ¬ OrderedSplit (X t) (G t) :=
  ⟨isSplit t,(decorated t).excludes (sym t) (loop t)⟩

theorem linear (t : ℕ) :
    ∃ D : ℕ, 0 < D ∧ ∀ᶠ k : ℕ in atTop, ∃ N : ℕ,
      IsLeast {n | Universal (X t) (G t) k n} N ∧ k ≤ D*N ∧ N ≤ 2*k-1 :=
  decorated_threshold (sym t) (loop t) (decorated t)

end Rainbow.Graph.Example
