import Rainbow.Branches
import Rainbow.BookUpper

/-! Fixed books with arbitrary branches, including attachments at pages. -/
namespace Rainbow.Graph
open Finset Book Filter

variable {W : Type*} [DecidableEq W] {G : W → W → Prop} {X : Finset W} {t m : ℕ}

/-- An induced book from which the target can be grown one vertex at
a time with at most one edge back. -/
def BranchedBook (X : Finset W) (G : W → W → Prop) (t : ℕ) : Prop :=
  ∃ e : Node t → W, Function.Injective e ∧ (∀ u, e u ∈ X) ∧
    (∀ u v, adj t u v ↔ G (e u) (e v)) ∧ Branches (univ.image e) X G

theorem BranchedBook.restrict {V C : Type*} {c : V → V → C}
    (p : BranchedBook X G t) (h : Copy c X G) : Copy c univ (adj t) := by
  obtain ⟨e,inj,mem,arc,_⟩ := p
  obtain ⟨f,fi,rain⟩ := h
  refine ⟨f ∘ e,fun _ _ _ _ eq => inj (fi (mem _) (mem _) eq),?_⟩
  intro x _ y _ xy u _ v _ uv eq
  rcases rain _ (mem x) _ (mem y) ((arc _ _).mp xy)
    _ (mem u) _ (mem v) ((arc _ _).mp uv) eq with a|a
  · exact .inl ⟨inj a.1,inj a.2⟩
  exact .inr ⟨inj a.1,inj a.2⟩

/-- A common realizable distribution, even when the target is specified
after the colouring. Both the page count and size bound are fixed. -/
theorem branches_witness (t m : ℕ) :
    ∃ L : ℕ, 0 < L ∧ ∀ᶠ k : ℕ in atTop,
    let n := ⌊cubeScale k / L⌋₊
    ∃ w : Fin k → ℕ, (∑ i, w i) = n.choose 2 ∧
      (∃ c : Fin n → Fin n → Fin k, Matches w c) ∧
      ∀ c : Fin n → Fin n → Fin k, Matches w c →
        ∀ (U : Type*) [DecidableEq U] (T : Finset U) (H : U → U → Prop),
        (∀ x y, H x y → H y x) → (∀ x, ¬ H x x) →
        T.card ≤ m → BranchedBook T H t → Copy c T H := by
  classical
  let h := 3 + m + m*m
  obtain ⟨L,pos,hit⟩ := deep_witness t h (by unfold h; omega)
  refine ⟨L,pos,?_⟩
  filter_upwards [hit] with k forcing
  obtain ⟨w,ws,ex,all⟩ := forcing
  refine ⟨w,ws,ex,?_⟩
  rintro c hc U inst T H sym loop lim ⟨e,inj,mem,arc,br⟩
  obtain ⟨f,loc,fi,rain⟩ := all c hc
  let R := univ.image e
  have sub : R ⊆ T := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact mem i
  have ne : R.Nonempty := ⟨e l,mem_image_of_mem _ (mem_univ _)⟩
  apply extend_core (S := univ) (h := h) hc.1 sym loop ne sub br
    (by unfold h; omega) ((Nat.mul_le_mul lim lim).trans (by unfold h; omega))
  let g := f ∘ Function.invFun e
  have read (u) : g (e u) = f u := congrArg f (Function.leftInverse_invFun inj u)
  refine ⟨g,?_,?_,?_⟩
  · intro x hx
    exact loc _
  · intro x hx y hy eq
    obtain ⟨a,_,rfl⟩ := mem_image.mp hx
    obtain ⟨b,_,rfl⟩ := mem_image.mp hy
    rw [read,read] at eq
    exact congrArg e (fi eq)
  · intro x hx y hy xy u hu v hv uv eq
    obtain ⟨a,_,rfl⟩ := mem_image.mp hx
    obtain ⟨b,_,rfl⟩ := mem_image.mp hy
    obtain ⟨i,_,rfl⟩ := mem_image.mp hu
    obtain ⟨j,_,rfl⟩ := mem_image.mp hv
    simp only [read] at eq
    rcases rain a b ((arc _ _).mpr xy) i j ((arc _ _).mpr uv) eq with z|z
    · exact .inl ⟨congrArg e z.1,congrArg e z.2⟩
    exact .inr ⟨congrArg e z.1,congrArg e z.2⟩

theorem branches_order (t m : ℕ) (ht : 3 ≤ t) :
    ∃ L : ℕ, 0 < L ∧ ∀ᶠ k : ℕ in atTop,
      ∀ (U : Type*) [DecidableEq U] (T : Finset U) (H : U → U → Prop),
        (∀ x y, H x y → H y x) → (∀ x, ¬ H x x) → T.card ≤ m → BranchedBook T H t →
        ∃ N : ℕ, IsLeast {n | Universal T H k n} N ∧
          cubeScale k / L < N ∧ (N:ℝ) ≤ 12289*cubeScale k := by
  classical
  obtain ⟨L,pos,hit⟩ := branches_witness t m
  refine ⟨L,pos,?_⟩
  filter_upwards [hit,eventually_ge_atTop 1] with k hl hk U inst T H sym loop lim p
  have big : 1 ≤ cubeScale k :=
    Real.one_le_rpow (by exact_mod_cast hk) (by norm_num)
  have up : Universal T H k ⌈12288*cubeScale k⌉₊ := by
    intro n hn w hw
    obtain ⟨c,⟨sc,v⟩,_,free⟩ := all_books (n := n) hk
      ((Nat.le_ceil _).trans (Nat.cast_le.mpr hn)) hw
    exact ⟨c,sc,v,fun cp => free t ht (p.restrict cp)⟩
  have ex : ∃ N, Universal T H k N := ⟨_,up⟩
  refine ⟨Nat.find ex,Nat.isLeast_find ex,?_,?_⟩
  · apply (Nat.floor_lt (by positivity)).mp
    by_contra! low
    obtain ⟨w,ws,_,force⟩ := hl
    obtain ⟨c,sc,v,nc⟩ := Nat.find_spec ex _ low w ws
    exact nc (force c ⟨sc,v⟩ U T H sym loop lim p)
  · have hn : (Nat.find ex:ℝ) ≤ ↑⌈12288*cubeScale k⌉₊ := Nat.cast_le.mpr (Nat.find_min' ex up)
    have h' := Nat.ceil_lt_add_one (by positivity : 0 ≤ 12288*cubeScale k)
    linarith only [hn,h',big]

end Rainbow.Graph
