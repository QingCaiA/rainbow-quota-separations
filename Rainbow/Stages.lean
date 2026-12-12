import Rainbow.FourCuts

/-! Restore the four missing edges in order of their larger endpoints. -/
noncomputable section
namespace Rainbow.Graph.Example
open Finset

def stage (t i x y : ℕ) :=
  H t x y ∨ (G t x y ∧ ((0 < i ∧ max x y < i+3) ∨ 4 ≤ i))

noncomputable instance stageDec (t i : ℕ) : DecidableRel (stage t i) :=
  fun x y => by unfold stage; infer_instance

theorem start (t : ℕ) : stage t 0 = H t := by
  funext x y
  simp [stage]

theorem finish (t : ℕ) : stage t 4 = G t := by
  funext x y
  exact propext ⟨fun h => h.elim (fun e => e.1) (fun e => e.1),
    fun e => Or.inr ⟨e,Or.inr le_rfl⟩⟩

theorem stage_sub (t i x y : ℕ) (h : stage t i x y) : G t x y :=
  h.elim (fun e => e.1) (fun e => e.1)

noncomputable def added (i : ℕ) : ℕ × ℕ :=
  if i = 0 then (1,3) else if i = 1 then (3,4) else if i = 2 then (3,5) else (6,7)

theorem single_edge (t i : ℕ) (hi : i < 4) :
    added i ∈ removed ∧ (added i).1 < (added i).2 ∧
    (∀ x y, stage t i x y → stage t (i+1) x y) ∧
    ∀ x y, x < y → (stage t (i+1) x y ∧ ¬ stage t i x y ↔ (x,y) = added i) := by
  have h : i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by omega
  refine ⟨?_,?_,?_,?_⟩
  · rcases h with rfl|rfl|rfl|rfl <;> decide
  · rcases h with rfl|rfl|rfl|rfl <;> decide
  · rintro x y (e|⟨e,r⟩)
    · exact .inl e
    exact .inr ⟨e,by omega⟩
  intro x y lt
  constructor
  · rintro ⟨e,out⟩
    have no : ¬ H t x y := fun z => out (.inl z)
    have g := stage_sub _ _ _ _ e
    have r := e.resolve_left no
    have small : ¬ ((0 < i ∧ max x y < i+3) ∨ 4 ≤ i) := fun s => out (.inr ⟨g,s⟩)
    have mem : (x,y) ∈ removed := by
      by_contra n
      refine no ⟨g,n,?_⟩
      simp only [removed,mem_insert,mem_singleton,Prod.mk.injEq]; omega
    simp only [removed,mem_insert,mem_singleton,Prod.mk.injEq] at mem
    have := r.2
    unfold added
    split_ifs <;> apply Prod.ext <;> dsimp <;> omega
  · intro eq
    have mem : (x,y) ∈ removed := by
      rw [eq]
      rcases h with rfl|rfl|rfl|rfl <;> decide
    obtain ⟨_,_,g,no⟩ := ((exactly_four t).2 x y lt).mp mem
    have lim : ((0 < i+1 ∧ max x y < i+1+3) ∨ 4 ≤ i+1) ∧
        ¬ ((0 < i ∧ max x y < i+3) ∨ 4 ≤ i) := by
      rcases h with rfl|rfl|rfl|rfl <;> simp [added] at eq <;> omega
    exact ⟨.inr ⟨g,lim.1⟩,fun old => lim.2 (old.resolve_left no).2⟩

/-- Every intermediate graph shares all the coarse data used for
comparison, including the same induced book and the same maximal spine. -/
theorem stage_data (t i : ℕ) :
    (∀ x y, stage t i x y → stage t i y x) ∧ (∀ x, ¬ stage t i x x) ∧
    Connected (stage t i) (X t) ∧ DegeneracyTwo (stage t i) (X t) ∧
    Split (X t) (stage t i) ∧
    (∀ u v, Book.adj (t+2) u v ↔ stage t i (embed t u) (embed t v)) ∧
    stage t i 0 2 ∧ ((X t).filter (fun z => stage t i 0 z ∧ stage t i 2 z)).card = t+2 ∧
    ∀ x ∈ X t, ∀ y ∈ X t, stage t i x y →
      ((X t).filter (fun z => stage t i x z ∧ stage t i y z)).card ≤ t+2 := by
  have sub := stage_sub t i
  have cap (x) (hx : x ∈ X t) (y) (hy : y ∈ X t) (e : stage t i x y) :
      ((X t).filter (fun z => stage t i x z ∧ stage t i y z)).card ≤ t+2 := by
    apply le_trans _ (book_cap t x hx y hy (sub _ _ e))
    apply card_le_card
    intro z hz
    obtain ⟨m,a,b⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨m,sub _ _ a,sub _ _ b⟩
  have spine : stage t i 0 2 := Or.inl (shared_peak t).1
  refine ⟨?_,fun x e => loop t x (sub _ _ e),?_,?_,?_,?_,spine,?_,cap⟩
  · rintro x y (e|⟨e,r⟩)
    · exact .inl (cut_sym _ _ _ e)
    exact .inr ⟨sym _ _ _ e,by rwa [max_comm]⟩
  · refine ⟨(cut_connected t).1,?_⟩
    intro T ss ne
    obtain ⟨x,hx,out,y,hy,e⟩ := (cut_connected t).2 T ss ne
    exact ⟨x,hx,out,y,hy,Or.inl e⟩
  · constructor
    · intro T st ne
      obtain ⟨x,hx,b⟩ := (degeneracy t).1 T st ne
      exact ⟨x,hx,le_trans (card_le_card (fun y h =>
        mem_filter.mpr ⟨(mem_filter.mp h).1,sub x y (mem_filter.mp h).2⟩)) b⟩
    obtain ⟨T,st,ne,many⟩ := (cut_degeneracy t).2
    exact ⟨T,st,ne,fun x hx => le_trans (many x hx) (card_le_card (fun _ h =>
      mem_filter.mpr ⟨(mem_filter.mp h).1,Or.inl (mem_filter.mp h).2⟩))⟩
  · have lift (S) : HasCycle (stage t i) S → HasCycle (G t) S := by
      rintro ⟨l,f,a,b,c,d⟩
      exact ⟨l,f,a,b,c,fun j h => ⟨(d j h).1,sub _ _ (d j h).2⟩⟩
    obtain ⟨U,st,l,r,c⟩ := isSplit t
    exact ⟨U,st,mt (lift _) l,mt (lift _) r,fun x hx a ha b hb d hd e f g =>
      c x hx a ha b hb d hd (sub _ _ e) (sub _ _ f) (sub _ _ g)⟩
  · exact fun u v => ⟨fun a => Or.inl ((same_book t u v).mp a),
      fun a => ((induced_map t).2.2 u v).mpr (sub _ _ a)⟩
  · refine le_antisymm (cap _ (mem_range.mpr (by omega)) _ (mem_range.mpr (by omega)) spine) ?_
    rw [← (shared_peak t).2.2.1]
    apply card_le_card
    intro z hz
    obtain ⟨m,a,b⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨m,Or.inl a,Or.inl b⟩
end Rainbow.Graph.Example
