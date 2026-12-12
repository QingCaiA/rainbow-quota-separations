import Rainbow.Criteria
import Rainbow.BookGraph

/-!
# A family of split 2-trees

Start with triangle 012. Add 3 on 01, 4 on 03, 5 on 13,
6 on 02 and 7 on 26. Each subsequent vertex is a page on 02.
-/

noncomputable section
namespace Rainbow.Graph.Example
open Finset

noncomputable def X (t : ℕ) := range (8+t)

noncomputable def lo (y : ℕ) := if y = 5 then 1 else if y = 7 then 2 else 0

noncomputable def hi (y : ℕ) := if y ≤ 3 then 1 else if y ≤ 5 then 3 else if y = 7 then 6 else 2

/-- The link to an earlier vertex. For y = 1 only lo is earlier. -/
def step (t x y : ℕ) := y < 8+t ∧ x < y ∧ (x = lo y ∨ x = hi y)

def G (t x y : ℕ) := step t x y ∨ step t y x

noncomputable instance dec (t : ℕ) : DecidableRel (G t) := fun x y => by unfold G step; infer_instance

theorem size (t : ℕ) : (X t).card = 8+t := card_range _

theorem sym (t : ℕ) : ∀ x y, G t x y → G t y x := fun _ _ h => Or.symm h

theorem loop (t : ℕ) : ∀ x, ¬ G t x x := by
  intro x
  simp [G,step]

private lemma earlier {x y t : ℕ} (lt : x < y) (e : G t y x) : x = lo y ∨ x = hi y :=
  (e.resolve_left (fun h => not_lt_of_ge lt.le h.2.1)).2.2

private lemma parents (t y : ℕ) (hy : 2 ≤ y) :
    lo y < hi y ∧ hi y < y ∧ G t (lo y) (hi y) := by
  by_cases large : 8 ≤ y
  · have a : lo y = 0 := by unfold lo; split_ifs <;> omega
    have b : hi y = 2 := by unfold hi; split_ifs <;> omega
    rw [a,b]
    exact ⟨by decide,by omega,Or.inl ⟨by omega,by decide,Or.inl rfl⟩⟩
  rcases (show y=2 ∨ y=3 ∨ y=4 ∨ y=5 ∨ y=6 ∨ y=7 by omega) with
    rfl|rfl|rfl|rfl|rfl|rfl <;> simp [lo,hi,G,step] <;> omega

/-- Start with 01. Each subsequent vertex has precisely two earlier
neighbours, and those neighbours form an edge. -/
def TwoTree (n : ℕ) (H : ℕ → ℕ → Prop) [DecidableRel H] : Prop :=
  2 ≤ n ∧ (∀ x y, H x y → H y x) ∧ (∀ x, ¬ H x x) ∧ H 0 1 ∧
  ∀ y < n, 2 ≤ y →
    ((range y).filter (H y)).card = 2 ∧
    ∀ a b, a < y → b < y → H y a → H y b → a ≠ b → H a b

theorem order (t : ℕ) : TwoTree (8+t) (G t) := by
  refine ⟨by omega,sym t,loop t,Or.inl ⟨by omega,by decide,Or.inl rfl⟩,?_⟩
  intro y hy ge
  obtain ⟨ab,bl,edge⟩ := parents t y ge
  have eq : (range y).filter (G t y) = {lo y,hi y} := by
    ext x
    simp only [mem_filter,mem_range,mem_insert,mem_singleton]
    constructor
    · exact fun h => earlier h.1 h.2
    · rintro (rfl|rfl)
      · exact ⟨ab.trans bl,Or.inr ⟨hy,ab.trans bl,Or.inl rfl⟩⟩
      · exact ⟨bl,Or.inr ⟨hy,bl,Or.inr rfl⟩⟩
  refine ⟨by rw [eq,card_pair ab.ne],?_⟩
  intro a b ay by' ya yb ne
  rcases earlier ay ya with rfl|rfl <;> rcases earlier by' yb with rfl|rfl
  · exact (ne rfl).elim
  · exact edge
  · exact sym _ _ _ edge
  · exact (ne rfl).elim

theorem connected (t : ℕ) : Connected (G t) (X t) := by
  have zero : 0 ∈ X t := mem_range.mpr (by omega)
  have down (x : ℕ) (hx : x ∈ X t) (nz : x ≠ 0) :
      ∃ y ∈ X t, y < x ∧ G t y x := by
    have lt : lo x < x := by unfold lo; split_ifs <;> omega
    have h := mem_range.mp hx
    exact ⟨lo x,mem_range.mpr (lt.trans h),lt,Or.inl ⟨h,lt,Or.inl rfl⟩⟩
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
    exact ⟨x,mx,nx,y,inside,sym _ _ _ adj⟩
  · let x := T.min' ne
    have hx : x ∈ T := T.min'_mem ne
    obtain ⟨y,my,lt,adj⟩ := down x (sub.1 hx) (fun e => hz (e ▸ hx))
    exact ⟨y,my,fun h => not_lt_of_ge (T.min'_le y h) lt,x,hx,adj⟩

private lemma tri (t : ℕ) (x y : ℕ) (hx : x < 3) (hy : y < 3) (ne : x ≠ y) :
    G t x y := by
  have arc (a b : ℕ) (lt : a < b) (hb : b < 3) : step t a b := by
    refine ⟨by omega,lt,?_⟩
    have l : lo b = 0 := by unfold lo; split_ifs <;> omega
    have h : hi b = 1 := if_pos (by omega)
    rw [l,h]
    omega
  exact (lt_or_gt_of_ne ne).imp (fun h => arc x y h hy) (fun h => arc y x h hx)

private lemma core_degree (t x : ℕ) (hx : x ∈ range 3) :
    2 ≤ ((range 3).filter (G t x)).card := by
  have sub : (range 3).erase x ⊆ (range 3).filter (G t x) := by
    intro y hy
    obtain ⟨ne,my⟩ := mem_erase.mp hy
    exact mem_filter.mpr ⟨my,tri t x y (mem_range.mp hx) (mem_range.mp my) ne.symm⟩
  have h := card_le_card sub
  rwa [card_erase_of_mem hx,card_range] at h

theorem degeneracy (t : ℕ) : DegeneracyTwo (G t) (X t) := by
  constructor
  · intro T _ ne
    let y := T.max' ne
    have sub : T.filter (G t y) ⊆ {lo y,hi y} := by
      intro x hx
      obtain ⟨mx,e⟩ := mem_filter.mp hx
      have lt : x < y := lt_of_le_of_ne (T.le_max' x mx) (fun h => loop t y (h ▸ e))
      simpa only [mem_insert,mem_singleton] using earlier lt e
    refine ⟨y,T.max'_mem ne,(card_le_card sub).trans ?_⟩
    exact (card_insert_le _ _).trans (by simp)
  · exact ⟨range 3,range_mono (by omega : 3 ≤ 8+t),⟨0,by decide⟩,core_degree t⟩

theorem decorated (t : ℕ) : Decorated (X t) (G t) := by
  refine ⟨range 3,range_mono (by omega : 3 ≤ 8+t),⟨0,by decide⟩,?_⟩
  intro x hx
  constructor
  · obtain ⟨a,ha,b,hb,ne⟩ := one_lt_card.mp (core_degree t x hx)
    exact ⟨a,(mem_filter.mp ha).1,b,(mem_filter.mp hb).1,ne,
      (mem_filter.mp ha).2,(mem_filter.mp hb).2⟩
  · have := mem_range.mp hx
    rcases (show x = 0 ∨ x = 1 ∨ x = 2 by omega) with rfl|rfl|rfl
    · refine ⟨3,?_,4,?_,by decide,?_,?_,?_⟩ <;> simp [X,G,step,lo,hi] <;> omega
    · refine ⟨3,?_,5,?_,by decide,?_,?_,?_⟩ <;> simp [X,G,step,lo,hi] <;> omega
    · refine ⟨6,?_,7,?_,by decide,?_,?_,?_⟩ <;> simp [X,G,step,lo,hi] <;> omega

private lemma forest (t : ℕ) (T : Finset ℕ)
    (one : ∀ x ∈ T, ∀ a ∈ T, ∀ b ∈ T, a < x → b < x → G t x a → G t x b → a = b) :
    ¬ HasCycle (G t) T := by
  rintro ⟨l,f,p⟩
  let S := (range l).image f
  have ne : S.Nonempty := ⟨f 0,mem_image_of_mem _ (mem_range.mpr (by have := p.1; omega))⟩
  let x := S.max' ne
  have hx : x ∈ S := S.max'_mem ne
  obtain ⟨a,b,ab,ax,xb⟩ := p.two hx
  obtain ⟨ma,_,ea⟩ := p.arc ax
  obtain ⟨_,mb,eb⟩ := p.arc xb
  have al : a < x := lt_of_le_of_ne (S.le_max' _ ma) (fun h => loop t x (h ▸ ea))
  have bl : b < x := lt_of_le_of_ne (S.le_max' _ mb) (fun h => loop t x (h ▸ eb))
  exact ab (one x (p.sub hx) a (p.sub ma) b (p.sub mb) al bl (sym _ _ _ ea) eb)

noncomputable def L (t : ℕ) := X t \ {2,3}

theorem isSplit (t : ℕ) : Split (X t) (G t) := by
  have right (x : ℕ) (hx : x ∈ X t \ L t) : x = 2 ∨ x = 3 := by
    simp only [L,mem_sdiff,mem_insert,mem_singleton] at hx
    exact Classical.byContradiction fun h => hx.2 ⟨hx.1,h⟩
  refine ⟨L t,sdiff_subset,forest t _ ?_,forest t _ ?_,?_⟩
  · intro x hx a ha b hb ax bx ea eb
    have a' := earlier ax ea
    have b' := earlier bx eb
    simp only [L,mem_sdiff,mem_insert,mem_singleton] at hx ha hb
    unfold lo hi at a' b'
    split_ifs at a' b' <;> omega
  · intro x hx a ha b hb ax bx _ _
    have := right x hx
    have := right a ha
    have := right b hb
    omega
  · intro x _ a ha b hb d hd _ _ _
    have := right a ha
    have := right b hb
    have := right d hd
    omega

/-- The original triangle contributes page 1, then come 6 and the extra pages. -/
noncomputable def page (i : ℕ) := if i = 0 then 1 else if i = 1 then 6 else i+6

noncomputable def embed (t : ℕ) (u : Book.Node (t+2)) : ℕ :=
  Option.rec (motive := fun _ => ℕ) 0
    (fun v => Option.rec (motive := fun _ => ℕ) 2 (fun i => page i.val) v) u

private lemma no_pages (t i j : ℕ) : ¬ step t (page i) (page j) := by
  rintro ⟨_,lt,h⟩
  have p (m : ℕ) : page m = 1 ∨ page m = 6 ∨ 8 ≤ page m := by
    unfold page
    split_ifs <;> omega
  have pi := p i
  have pj := p j
  unfold lo hi at h
  split_ifs at h <;> omega

private lemma back (t : ℕ) (u v : Book.Node (t+2))
    (e : G t (embed t u) (embed t v)) : Book.adj (t+2) u v := by
  rcases u with _|(_|i) <;> rcases v with _|(_|j)
  · exact (loop t _ e).elim
  · exact Or.inl (Or.inl ⟨rfl,rfl⟩)
  · exact Or.inl (Or.inr (Or.inl ⟨j,rfl,rfl⟩))
  · exact Or.inr (Or.inl ⟨rfl,rfl⟩)
  · exact (loop t _ e).elim
  · exact Or.inl (Or.inr (Or.inr ⟨j,rfl,rfl⟩))
  · exact Or.inr (Or.inr (Or.inl ⟨i,rfl,rfl⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨i,rfl,rfl⟩))
  · exact (e.elim (no_pages t i.val j.val) (no_pages t j.val i.val)).elim

theorem induced_map (t : ℕ) :
    Function.Injective (embed t) ∧ (∀ u, embed t u ∈ X t) ∧
      ∀ u v, Book.adj (t+2) u v ↔ G t (embed t u) (embed t v) := by
  have m (i : Fin (t+2)) : page i.val < 8+t := by
    unfold page
    split_ifs <;> omega
  have a (i : Fin (t+2)) : G t 0 (page i.val) ∧ G t 2 (page i.val) := by
    have hi' := m i
    by_cases h : i.val = 0
    · rw [show page i.val = 1 by simp [page,h]]
      exact ⟨tri t 0 1 (by decide) (by decide) (by decide),
        tri t 2 1 (by decide) (by decide) (by decide)⟩
    have h' : page i.val = 6 ∨ 8 ≤ page i.val := by unfold page; split_ifs <;> omega
    have low : lo (page i.val) = 0 := by unfold lo; split_ifs <;> omega
    have high : hi (page i.val) = 2 := by unfold hi; split_ifs <;> omega
    exact ⟨Or.inl ⟨hi',by omega,Or.inl low.symm⟩,Or.inl ⟨hi',by omega,Or.inr high.symm⟩⟩
  have arc (u v : Book.Node (t+2)) (h : Book.arc u v) : G t (embed t u) (embed t v) := by
    rcases h with ⟨rfl,rfl⟩|⟨i,rfl,rfl⟩|⟨i,rfl,rfl⟩
    · exact tri t 0 2 (by decide) (by decide) (by decide)
    · exact (a i).1
    · exact (a i).2
  refine ⟨?_,?_,fun u v =>
    ⟨fun h => Or.elim h (arc u v) (fun e => sym _ _ _ (arc v u e)),back t u v⟩⟩
  · rintro (_|(_|i)) (_|(_|j)) eq <;> simp only [embed,page] at eq ⊢
    all_goals try omega
    all_goals split_ifs at eq <;> first | omega | exact congrArg some (congrArg some (Fin.ext (by omega)))
  · rintro (_|(_|i))
    · exact mem_range.mpr (by change 0 < 8+t; omega)
    · exact mem_range.mpr (by change 2 < 8+t; omega)
    · exact mem_range.mpr (m i)

theorem induced (t : ℕ) :
    ∃ f : Book.Node (t+2) → ℕ, Function.Injective f ∧
      (∀ u, f u ∈ X t) ∧ ∀ u v, Book.adj (t+2) u v ↔ G t (f u) (f v) :=
  ⟨embed t,induced_map t⟩

theorem book (t : ℕ) :
    ∃ f : Book.Node (t+2) → ℕ, Function.Injective f ∧
      (∀ u, f u ∈ X t) ∧ ∀ u v, Book.adj (t+2) u v → G t (f u) (f v) := by
  obtain ⟨f,hf,m,arc⟩ := induced t
  exact ⟨f,hf,m,fun u v => (arc u v).mp⟩

-- The base case is small enough for kernel reduction.
set_option maxHeartbeats 800000 in
private lemma base_bound :
    ∀ x ∈ X 0, ∀ y ∈ X 0, G 0 x y →
      ((X 0).filter (fun z => G 0 x z ∧ G 0 y z)).card ≤ 2 := by
  decide

private lemma extra (t x : ℕ) (hx : 8 ≤ x) (y : ℕ) (e : G t x y) : y = 0 ∨ y = 2 := by
  have low (k : ℕ) (h : 8 ≤ k) : lo k = 0 := by unfold lo; split_ifs <;> omega
  have high (k : ℕ) (h : 8 ≤ k) : hi k = 2 := by unfold hi; split_ifs <;> omega
  rcases e with ⟨_,lt,r⟩|⟨_,_,r⟩
  · rw [low y (by omega),high y (by omega)] at r
    omega
  · rwa [low x hx,high x hx] at r

/-- Every edge has at most t+2 common neighbours, including when t=0. -/
theorem book_cap (t : ℕ) (x : ℕ) (_hx : x ∈ X t) (y : ℕ) (_hy : y ∈ X t) (e : G t x y) :
    ((X t).filter (fun z => G t x z ∧ G t y z)).card ≤ t+2 := by
  let C := (X t).filter (fun z => G t x z ∧ G t y z)
  by_cases small : x < 8 ∧ y < 8
  · have old (a b : ℕ) (ha : a < 8) (hb : b < 8) (edge : G t a b) : G 0 a b := by
      rcases edge with ⟨_,f⟩|⟨_,f⟩
      · exact Or.inl ⟨hb,f⟩
      · exact Or.inr ⟨ha,f⟩
    let D := (X 0).filter (fun z => G 0 x z ∧ G 0 y z)
    have bd : D.card ≤ 2 := base_bound x (mem_range.mpr small.1)
      y (mem_range.mpr small.2) (old x y small.1 small.2 e)
    have sub : C ⊆ (X t \ X 0) ∪ D := by
      intro z hz
      obtain ⟨mz,ez,fz⟩ := mem_filter.mp hz
      by_cases h : z ∈ X 0
      · have lt : z < 8 := mem_range.mp h
        exact mem_union_right _ (mem_filter.mpr ⟨h,old _ _ small.1 lt ez,old _ _ small.2 lt fz⟩)
      · exact mem_union_left _ (mem_sdiff.mpr ⟨mz,h⟩)
    have cap := (card_le_card sub).trans (card_union_le _ _)
    rw [card_sdiff (show X 0 ⊆ X t from range_mono (by omega)),size,size] at cap
    change C.card ≤ t+2
    omega
  · have sub : C ⊆ {0,2} := by
      intro z hz
      obtain ⟨_,ez,fz⟩ := mem_filter.mp hz
      simp only [mem_insert,mem_singleton]
      by_cases h : 8 ≤ x
      · exact extra t x h z ez
      · exact extra t y (by omega) z fz
    exact (card_le_card sub).trans (by rw [card_pair (by decide)]; omega)

theorem book_peak (t : ℕ) :
    ∃ x ∈ X t, ∃ y ∈ X t, G t x y ∧
      ((X t).filter (fun z => G t x z ∧ G t y z)).card = t+2 := by
  obtain ⟨f,inj,m,arc⟩ := book t
  have edge : G t (f Book.l) (f Book.r) := arc _ _ (Or.inl (Or.inl ⟨rfl,rfl⟩))
  refine ⟨_,m Book.l,_,m Book.r,edge,le_antisymm
    (book_cap t _ (m _) _ (m _) edge) ?_⟩
  let g := fun i : Fin (t+2) => f (Book.leaf i)
  have gi : Function.Injective g := by
    intro i j eq
    exact Option.some.inj (Option.some.inj (inj eq))
  have sub : univ.image g ⊆ (X t).filter (fun z => G t (f Book.l) z ∧ G t (f Book.r) z) := by
    intro z hz
    obtain ⟨i,_,rfl⟩ := mem_image.mp hz
    exact mem_filter.mpr ⟨m _,arc _ _ (Or.inl (Or.inr (Or.inl ⟨i,rfl,rfl⟩))),
      arc _ _ (Or.inl (Or.inr (Or.inr ⟨i,rfl,rfl⟩)))⟩
  simpa only [card_image_of_injective _ gi,card_univ,Fintype.card_fin] using card_le_card sub

end Rainbow.Graph.Example
