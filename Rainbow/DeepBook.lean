import Rainbow.BookLower

/-! Place the book after h rounds of deleting vertices of low colour degree.
The surviving copy is available for extensions into earlier layers. -/
namespace Rainbow.Book
open Filter Finset

private lemma restricted_mass {V C : Type*} [DecidableEq V] [DecidableEq C]
    (c : V → V → C) (T : Finset V) (B : Finset C) :
    mass (fun x y : ↥T => c x y) univ B = mass c T B := by
  apply card_bij (fun p _ => (p.1.val,p.2.val))
  · rintro ⟨x,y⟩ h
    obtain ⟨_,_,ne,col⟩ := mem_pairs.mp h
    exact mem_pairs.mpr ⟨x.property,y.property,fun e => ne (Subtype.ext e),col⟩
  · rintro ⟨x,y⟩ _ ⟨u,v⟩ _ e
    exact Prod.ext (Subtype.ext (Prod.mk.inj e).1) (Subtype.ext (Prod.mk.inj e).2)
  · rintro ⟨x,y⟩ he
    obtain ⟨hx,hy,ne,col⟩ := mem_pairs.mp he
    exact ⟨(⟨x,hx⟩,⟨y,hy⟩),mem_pairs.mpr ⟨mem_univ _,mem_univ _,
      fun e => ne (congrArg Subtype.val e),col⟩,rfl⟩

/-- A finite local form of the forcing estimate, valid on any subset. -/
theorem force_on {V C : Type*} [DecidableEq V] [DecidableEq C] [Fintype C]
    {c : V → V → C} {T : Finset V} {B : Finset C} {b A t : ℕ}
    (H : Caps c T B b A) (cap : T.card ≤ A) (size : A*T.card ≤ b^3)
    (room : T.card^3 ≤ b^4) (many : coeff (2*(t-1)+1)*b^2 < mass c T B) :
    ∃ f : Node t → V, (∀ x, f x ∈ T) ∧ Function.Injective f ∧
      ∀ x y, adj t x y → ∀ u v, adj t u v → c (f x) (f y) = c (f u) (f v) →
        (x=u ∧ y=v) ∨ (x=v ∧ y=u) := by
  let d := fun x y : ↥T => c x y
  have hd : Caps d univ B b A :=
    ⟨fun x y => H.sym x y,H.pos,H.sq,
      fun i => (restricted_mass c T {i}).le.trans (H.all i),
      fun i hi => (restricted_mass c T {i}).le.trans (H.small i hi)⟩
  have hit : Graph.Copy d univ (adj t) := by
    by_contra bad
    obtain ⟨P⟩ := spine_cover hd.sym bad univ
    have bound := book_bound hd P (by simpa using cap) (by simpa using size) (by simpa using room)
    exact not_le_of_gt many (by rw [← restricted_mass c T B]; exact bound)
  obtain ⟨f,inj,rain⟩ := hit
  refine ⟨fun x => (f x).val,fun x => (f x).property,?_,?_⟩
  · intro x y e
    exact inj (mem_univ _) (mem_univ _) (Subtype.ext e)
  · exact fun x y hxy u v huv => rain x (mem_univ _) y (mem_univ _) hxy
      u (mem_univ _) v (mem_univ _) huv

/-- One realizable vector forces a copy in the h-th layer in every realization.
Only the constant in the four-thirds lower bound depends on the extra depth. -/
theorem deep_witness (t h : ℕ) (hh : 3 ≤ h) :
    ∃ L : ℕ, 0 < L ∧ ∀ᶠ k : ℕ in atTop,
    let n := ⌊cubeScale k / L⌋₊
    ∃ w : Fin k → ℕ, (∑ i, w i) = n.choose 2 ∧
      (∃ c : Fin n → Fin n → Fin k, Matches w c) ∧
      ∀ c : Fin n → Fin n → Fin k, Matches w c →
      ∃ f : Node t → Fin n, (∀ x, f x ∈ layer c h univ h) ∧ Function.Injective f ∧
        ∀ x y, adj t x y → ∀ u v, adj t u v → c (f x) (f y) = c (f u) (f v) →
          (x=u ∧ y=v) ∨ (x=v ∧ y=u) := by
  let q := 2*(t-1)+1
  obtain ⟨L,hL,budget⟩ := book_budget (coeff q + 40*h^3) (by unfold coeff; omega)
  refine ⟨L,hL,?_⟩
  filter_upwards [budget,eventually_ge_atTop 1] with k bill hk
  let n := ⌊cubeScale k / L⌋₊
  obtain ⟨_,b,A,w,B,ws,bp,ba,wa,wb,size,cap,room,large⟩ := bill
  refine ⟨w,ws,any_budget hk w ws,?_⟩
  rintro c ⟨sc,hw⟩
  have H : Caps c univ B b A :=
    ⟨sc,bp,ba,fun i => (hw i).le.trans (Nat.mul_le_mul_left _ (wa i)),
      fun i hi => (hw i).le.trans (Nat.mul_le_mul_left _ (wb i hi))⟩
  have hm : mass c univ B = 2 * ∑ i ∈ B, w i := by
    rw [mass_sum,mul_sum]
    exact sum_congr rfl fun i _ => hw i
  let T := layer c h univ h
  have loss := layer_mass (peel H hh) h
  rw [hm] at loss
  have tn : T.card ≤ n := (card_le_univ T).trans_eq (Fintype.card_fin _)
  apply force_on (H.sub (subset_univ T) (Subset.refl B)) (tn.trans cap)
    ((Nat.mul_le_mul_left _ tn).trans size) ((Nat.pow_le_pow_left tn _).trans room)
  have re : (coeff q + 40*h^3)*b^2 = coeff q*b^2 + h*(40*h^2*b^2) := by ring
  rw [re] at large
  change coeff q*b^2 < mass c (layer c h univ h) B
  omega

end Rainbow.Book
