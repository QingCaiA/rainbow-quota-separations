import Rainbow.BranchedBooks
import Rainbow.Witness

/-! A spanning comparison on exactly the same labels. -/
noncomputable section
namespace Rainbow.Graph.Example
open Finset Book

noncomputable def off : Finset ℕ := {3,4,5,7}

noncomputable def removed : Finset (ℕ × ℕ) := {(1,3),(3,4),(3,5),(6,7)}

def H (t x y : ℕ) := G t x y ∧ (x,y) ∉ removed ∧ (y,x) ∉ removed

noncomputable instance cutDec (t : ℕ) : DecidableRel (H t) := fun x y => by unfold H; infer_instance

theorem cut_sym (t : ℕ) : ∀ x y, H t x y → H t y x :=
  fun x y e => ⟨sym t x y e.1,e.2.2,e.2.1⟩

theorem cut_loop (t : ℕ) : ∀ x, ¬ H t x x := fun x e => loop t x e.1

theorem exactly_four (t : ℕ) :
    removed.card = 4 ∧ ∀ x y, x < y →
      ((x,y) ∈ removed ↔ x ∈ X t ∧ y ∈ X t ∧ G t x y ∧ ¬ H t x y) := by
  refine ⟨by decide,?_⟩
  intro x y lt
  constructor
  · intro h
    have bad : ¬ H t x y := fun e => e.2.1 h
    refine ⟨?_,?_,?_,bad⟩ <;>
      simp only [removed,mem_insert,mem_singleton,Prod.mk.injEq] at h
    · apply mem_range.mpr; omega
    · apply mem_range.mpr; omega
    · rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
        simp [G,step,lo,hi] <;> omega
  rintro ⟨_,_,g,bad⟩
  by_contra h
  apply bad
  refine ⟨g,h,?_⟩
  simp only [removed,mem_insert,mem_singleton,Prod.mk.injEq]
  omega

theorem leaves (t x : ℕ) (hx : x ∈ off) (y : ℕ) : H t x y ↔ y = lo x := by
  simp only [off,mem_insert,mem_singleton] at hx
  constructor
  · rintro ⟨e,l,r⟩
    simp only [removed,mem_insert,mem_singleton,Prod.mk.injEq] at l r
    rcases e with ⟨_,lt,p⟩|⟨_,lt,p⟩
    · unfold lo hi at *
      split_ifs at * <;> omega
    · unfold lo hi at *
      split_ifs at * <;> omega
  · rintro rfl
    rcases hx with rfl|rfl|rfl|rfl <;> simp [H,G,step,lo,hi,removed] <;> omega

theorem image_book (t : ℕ) : univ.image (embed t) = X t \ off := by
  have sub : univ.image (embed t) ⊆ X t \ off := by
    intro x hx
    obtain ⟨u,_,rfl⟩ := mem_image.mp hx
    refine mem_sdiff.mpr ⟨(induced_map t).2.1 u,?_⟩
    rcases u with _|(_|i) <;> simp [embed,off,page]
    split_ifs <;> omega
  apply eq_of_subset_of_card_le sub
  have inside : off ⊆ X t := by
    intro x hx
    simp only [off,mem_insert,mem_singleton] at hx
    apply mem_range.mpr; omega
  rw [card_sdiff inside,size,show off.card = 4 by decide,
    card_image_of_injective _ (induced_map t).1,card_univ]
  simp only [Node,Fintype.card_option,Fintype.card_fin]
  omega

theorem same_book (t : ℕ) : ∀ u v, Book.adj (t+2) u v ↔ H t (embed t u) (embed t v) := by
  have safe (u v : Node (t+2)) : (embed t u,embed t v) ∉ removed := by
    have h : embed t v ∈ X t \ off := image_book t ▸ mem_image_of_mem _ (mem_univ _)
    have out := (mem_sdiff.mp h).2
    simp only [off,removed,mem_insert,mem_singleton,Prod.mk.injEq] at out ⊢
    omega
  intro u v
  rw [(induced_map t).2.2 u v]
  exact ⟨fun e => ⟨e,safe u v,safe v u⟩,fun e => e.1⟩

theorem cut_branches (t : ℕ) : BranchedBook (X t) (H t) (t+2) := by
  refine ⟨embed t,(induced_map t).1,(induced_map t).2.1,same_book t,?_⟩
  intro T sub small
  rw [image_book] at small
  obtain ⟨x,hx,fresh⟩ := exists_of_ssubset small
  have out : x ∈ off := by
    by_contra h
    exact fresh (mem_sdiff.mpr ⟨sub hx,h⟩)
  rw [image_book]
  exact ⟨x,hx,fresh,fun a _ b _ ea eb =>
    ((leaves t x out a).mp ea).trans ((leaves t x out b).mp eb).symm⟩

theorem cut_split (t : ℕ) : Split (X t) (H t) := by
  have lift (S) : HasCycle (H t) S → HasCycle (G t) S := by
    rintro ⟨l,f,a,b,c,d⟩
    exact ⟨l,f,a,b,c,fun i h => ⟨(d i h).1,(d i h).2.1⟩⟩
  obtain ⟨U,sub,l,r,cap⟩ := isSplit t
  exact ⟨U,sub,mt (lift _) l,mt (lift _) r,
    fun x hx a ha b hb d hd e f g => cap x hx a ha b hb d hd e.1 f.1 g.1⟩

theorem cut_degeneracy (t : ℕ) : DegeneracyTwo (H t) (X t) := by
  constructor
  · intro T st ne
    obtain ⟨x,hx,b⟩ := (degeneracy t).1 T st ne
    exact ⟨x,hx,le_trans (card_le_card (fun _ h =>
      mem_filter.mpr ⟨(mem_filter.mp h).1,(mem_filter.mp h).2.1⟩)) b⟩
  refine ⟨range 3,range_mono (by omega : 3 ≤ 8+t),⟨0,by decide⟩,?_⟩
  intro x hx
  have xx := mem_range.mp hx
  have sub : (range 3).erase x ⊆ (range 3).filter (H t x) := by
    intro y hy
    obtain ⟨ne,my⟩ := mem_erase.mp hy
    have yy := mem_range.mp my
    refine mem_filter.mpr ⟨my,?_⟩
    simp only [H,G,step,lo,hi,removed,mem_insert,mem_singleton,Prod.mk.injEq]
    split_ifs <;> omega
  have h := card_le_card sub
  rwa [card_erase_of_mem hx,card_range] at h

theorem cut_cap (t x : ℕ) (hx : x ∈ X t) (y : ℕ) (hy : y ∈ X t) (e : H t x y) :
    ((X t).filter (fun z => H t x z ∧ H t y z)).card ≤ t+2 := by
  apply le_trans _ (book_cap t x hx y hy e.1)
  apply card_le_card
  intro z hz
  obtain ⟨a,b,c⟩ := mem_filter.mp hz
  exact mem_filter.mpr ⟨a,b.1,c.1⟩

theorem shared_peak (t : ℕ) :
    H t 0 2 ∧ G t 0 2 ∧
    ((X t).filter (fun z => H t 0 z ∧ H t 2 z)).card = t+2 ∧
    ((X t).filter (fun z => G t 0 z ∧ G t 2 z)).card = t+2 := by
  have e : H t 0 2 := (same_book t l r).mp (Or.inl (Or.inl ⟨rfl,rfl⟩))
  let f := fun i : Fin (t+2) => embed t (leaf i)
  have inj : Function.Injective f := fun _ _ eq =>
    Option.some.inj (Option.some.inj ((induced_map t).1 eq))
  have sub : univ.image f ⊆ (X t).filter (fun z => H t 0 z ∧ H t 2 z) := by
    intro z hz
    obtain ⟨i,_,rfl⟩ := mem_image.mp hz
    exact mem_filter.mpr ⟨(induced_map t).2.1 _,
      (same_book t l (leaf i)).mp (Or.inl (Or.inr (Or.inl ⟨i,rfl,rfl⟩))),
      (same_book t r (leaf i)).mp (Or.inl (Or.inr (Or.inr ⟨i,rfl,rfl⟩)))⟩
  have le := card_le_card sub
  rw [card_image_of_injective _ inj,card_univ,Fintype.card_fin] at le
  have grow : (X t).filter (fun z => H t 0 z ∧ H t 2 z) ⊆
      (X t).filter (fun z => G t 0 z ∧ G t 2 z) := by
    intro z hz
    obtain ⟨m,a,b⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨m,a.1,b.1⟩
  have cap := book_cap t 0 (mem_range.mpr (by omega)) 2 (mem_range.mpr (by omega)) e.1
  have := card_le_card grow
  exact ⟨e,e.1,by omega,by omega⟩

theorem cut_connected (t : ℕ) : Connected (H t) (X t) := by
  have zero : 0 ∈ X t := mem_range.mpr (by omega)
  have down (x : ℕ) (hx : x ∈ X t) (nz : x ≠ 0) :
      ∃ y ∈ X t, y < x ∧ H t y x := by
    have lt : lo x < x := by unfold lo; split_ifs <;> omega
    have h := mem_range.mp hx
    refine ⟨lo x,mem_range.mpr (lt.trans h),lt,?_⟩
    by_cases hx' : x ∈ off
    · exact cut_sym _ _ _ ((leaves t x hx' _).mpr rfl)
    refine ⟨Or.inl ⟨h,lt,Or.inl rfl⟩,?_,?_⟩ <;>
      simp only [off,removed,mem_insert,mem_singleton,Prod.mk.injEq] at hx' ⊢ <;> omega
  refine ⟨⟨0,zero⟩,?_⟩
  intro T sub ne
  by_cases hz : 0 ∈ T
  · let R := X t \ T
    obtain ⟨z,mz,nz⟩ := exists_of_ssubset sub
    have nr : R.Nonempty := ⟨z,mem_sdiff.mpr ⟨mz,nz⟩⟩
    let x := R.min' nr
    obtain ⟨mx,nx⟩ := mem_sdiff.mp (R.min'_mem nr)
    have nx' : x ∉ T := nx
    obtain ⟨y,my,lt,adj⟩ := down x mx (fun e => nx' (e.symm ▸ hz))
    have inside : y ∈ T := Classical.byContradiction fun h =>
      not_lt_of_ge (R.min'_le y (mem_sdiff.mpr ⟨my,h⟩)) lt
    exact ⟨x,mx,nx,y,inside,cut_sym _ _ _ adj⟩
  · let x := T.min' ne
    have hx : x ∈ T := T.min'_mem ne
    obtain ⟨y,my,lt,adj⟩ := down x (sub.1 hx) (fun e => hz (e ▸ hx))
    exact ⟨y,my,fun h => not_lt_of_ge (T.min'_le y h) lt,x,hx,adj⟩

end Rainbow.Graph.Example
