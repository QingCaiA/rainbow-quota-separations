import Rainbow.DeepBook

/-! Extend an arbitrary rainbow core out of the deepest layer, adding
one vertex at a time. The core edges need not form disjoint cycles. -/
namespace Rainbow.Graph
open Finset

variable {W V C : Type*} [DecidableEq W] {G : W → W → Prop}
    {T R X : Finset W} {c : V → V → C} {S : Finset V}

/-- In every intermediate set one can delete a non-core vertex with at
most one neighbour still present. This allows isolated tree components. -/
def Branches (R X : Finset W) (G : W → W → Prop) : Prop :=
  ∀ T ⊆ X, R ⊂ T → ∃ z ∈ T, z ∉ R ∧
    ∀ a ∈ T, ∀ b ∈ T, G z a → G z b → a = b

def Located (c : V → V → C) (S : Finset V) (X : Finset W) (G : W → W → Prop) : Prop :=
  ∃ f : W → V, (∀ x ∈ X, f x ∈ S) ∧ Set.InjOn f ↑X ∧
    ∀ x ∈ X, ∀ y ∈ X, G x y → ∀ u ∈ X, ∀ v ∈ X, G u v →
      c (f x) (f y) = c (f u) (f v) → (x=u ∧ y=v) ∨ (x=v ∧ y=u)

variable [DecidableEq V] [DecidableEq C] {h j : ℕ}

private lemma append_leaf (sc : ∀ x y, c x y = c y x)
    (sym : ∀ x y, G x y → G y x) (loop : ∀ x, ¬ G x x)
    {z : W} (hz : z ∉ T) (ne : T.Nonempty)
    (one : ∀ a ∈ T, ∀ b ∈ T, G z a → G z b → a = b)
    (sz : T.card ≤ h) (sq : T.card * T.card ≤ h)
    (old : Located c (layer c h S (j+1)) T G) :
    Located c (layer c h S j) (insert z T) G := by
  classical
  obtain ⟨f,loc,inj,rain⟩ := old
  have ex : ∃ a ∈ T, ∀ y ∈ T, G z y → y = a := by
    by_cases e : ∃ a ∈ T, G z a
    · obtain ⟨a,ha,ga⟩ := e
      exact ⟨a,ha,fun y hy gy => one y hy a ha gy ga⟩
    push_neg at e
    exact ⟨_,ne.choose_spec,fun y hy gy => (e y hy gy).elim⟩
  obtain ⟨a,ha,parent⟩ := ex
  let F := (T ×ˢ T).image (fun p => c (f p.1) (f p.2))
  obtain ⟨v,hv,fresh,clean⟩ := layer_next (loc a ha) (T.image f) F
    (card_image_le.trans sz) (card_image_le.trans (by rw [card_product]; exact sq))
  let g := Function.update f z v
  have same (x) (hx : x ∈ T) : g x = f x :=
    Function.update_of_ne (by rintro rfl; exact hz hx) _ _
  have new : g z = v := Function.update_self ..
  have desc (x) (hx : x ∈ insert z T) (y) (hy : y ∈ insert z T) (e : G x y) :
      (x ∈ T ∧ y ∈ T ∧ c (g x) (g y) = c (f x) (f y)) ∨
      (((x=z ∧ y=a) ∨ (x=a ∧ y=z)) ∧ c (g x) (g y) = c (f a) v) := by
    rcases mem_insert.mp hx with rfl|mx <;> rcases mem_insert.mp hy with rfl|my
    · exact (loop _ e).elim
    · rw [parent y my e,new,same a ha,sc v]
      exact .inr ⟨.inl ⟨rfl,rfl⟩,rfl⟩
    · rw [parent x mx (sym _ _ e),new,same a ha]
      exact .inr ⟨.inr ⟨rfl,rfl⟩,rfl⟩
    · exact .inl ⟨mx,my,by rw [same x mx,same y my]⟩
  have avoid (x) (hx : x ∈ T) (y) (hy : y ∈ T) : c (f a) v ≠ c (f x) (f y) :=
    fun e => clean (mem_image.mpr ⟨(x,y),mem_product.mpr ⟨hx,hy⟩,e.symm⟩)
  refine ⟨g,?_,?_,?_⟩
  · intro x hx
    rcases mem_insert.mp hx with rfl|mx
    · rw [new]; exact hv
    rw [same _ mx]
    exact layer_nested c h S (Nat.le_succ j) (loc _ mx)
  · intro x hx y hy e
    rcases mem_insert.mp hx with rfl|mx <;> rcases mem_insert.mp hy with rfl|my
    · rfl
    · exact (fresh (mem_image.mpr ⟨y,my,(same y my).symm.trans (e.symm.trans new)⟩)).elim
    · exact (fresh (mem_image.mpr ⟨x,mx,(same x mx).symm.trans (e.trans new)⟩)).elim
    · exact inj mx my ((same x mx).symm.trans (e.trans (same y my)))
  intro x hx y hy xy u hu w hw uw eq
  rcases desc x hx y hy xy with ⟨mx,my,e⟩|⟨i,e⟩ <;>
    rcases desc u hu w hw uw with ⟨mu,mw,d⟩|⟨l,d⟩
  · exact rain x mx y my xy u mu w mw uw (e.symm.trans (eq.trans d))
  · exact (avoid x mx y my (d.symm.trans (eq.symm.trans e))).elim
  · exact (avoid u mu w mw (e.symm.trans (eq.trans d))).elim
  · rcases i with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rcases l with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp

theorem extend_core (sc : ∀ x y, c x y = c y x)
    (sym : ∀ x y, G x y → G y x) (loop : ∀ x, ¬ G x x)
    (ne : R.Nonempty) (sub : R ⊆ X) (br : Branches R X G)
    (sz : X.card ≤ h) (sq : X.card * X.card ≤ h)
    (seed : Located c (layer c h S h) R G) : Copy c X G := by
  suffices aux : ∀ T ⊆ X, R ⊆ T → ∀ j : ℕ, j + T.card ≤ h →
      Located c (layer c h S j) T G by
    obtain ⟨f,_,inj,col⟩ := aux X Subset.rfl sub 0 (by omega)
    exact ⟨f,inj,col⟩
  intro T
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    intro st rt j size
    by_cases eq : R = T
    · subst T
      obtain ⟨f,loc,inj,col⟩ := seed
      exact ⟨f,fun x hx => layer_nested c h S (by omega : j ≤ h) (loc x hx),inj,col⟩
    obtain ⟨z,hz,out,one⟩ := br T st (Finset.ssubset_iff_subset_ne.mpr ⟨rt,eq⟩)
    have sr : R ⊆ T.erase z := fun a ha =>
      mem_erase.mpr ⟨by rintro rfl; exact out ha,rt ha⟩
    have ca := card_erase_add_one hz
    have inc : T.erase z ⊆ X := (erase_subset _ _).trans st
    have le := card_le_card inc
    have old := ih _ (erase_ssubset hz) inc sr (j+1) (by omega)
    have got := append_leaf sc sym loop (not_mem_erase z T) (ne.mono sr)
      (fun a ha b hb => one a (mem_erase.mp ha).2 b (mem_erase.mp hb).2)
      (by omega) ((Nat.mul_le_mul le le).trans sq) old
    rwa [insert_erase hz] at got

end Rainbow.Graph
