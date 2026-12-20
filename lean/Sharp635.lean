import Core635

/-!
For 7N < 104t, an admissible set contains at most ⌈N/2⌉ vertices
outside the free even set. The inequality is sharp for this argument.
-/

namespace Thresholds
open Finset
open scoped Classical

variable {t x y z u d N : ℕ} {S A F : Finset ℕ}

/-- An odd label is assigned to each vertex outside the free set.
In the last case the usual label 7u could already belong to 8u. -/
def Label (t x z : ℕ) : Prop :=
  (x % 2 = 1 ∧ z = x) ∨
  (∃ u, u % 2 = 1 ∧ t ≤ u ∧ x = 2*u ∧ z = u ∧ ¬(7 ∣ u ∧ 7*t ≤ u)) ∨
  (∃ u, u % 2 = 1 ∧ t ≤ u ∧ x = 4*u ∧ z = 3*u) ∨
  (∃ u, u % 2 = 1 ∧ t ≤ u ∧ x = 8*u ∧ z = 7*u) ∨
  (∃ u, u % 2 = 1 ∧ t ≤ u ∧ x = 14*u ∧ z = 13*u)

theorem label_exists (hx : 1 ≤ x) (hb : 7*x < 104*t) (hf : ¬Free t x) :
    ∃ z, Label t x z := by
  by_cases ho : x % 2 = 1
  · exact ⟨x, .inl ⟨ho, rfl⟩⟩
  have he : x % 2 = 0 := by omega
  have h : ∃ d : ℕ, d % 2 = 1 ∧ d ∣ x ∧ t ≤ d := by
    by_contra hn
    exact hf ⟨he, fun d hd hdx => by
      by_contra hl
      exact hn ⟨d,hd,hdx,by omega⟩⟩
  obtain ⟨d,hd,hdx,ht⟩ := h
  obtain ⟨a,rfl⟩ := Nat.dvd_iff_mod_eq_zero.mpr he
  have ha := odd_dvd_two hd hdx
  have hda := Nat.le_of_dvd (by omega) ha
  by_cases hoa : a % 2 = 1
  · by_cases h7 : 7 ∣ a ∧ 7*t ≤ a
    · obtain ⟨v,hv⟩ := h7.1
      exact ⟨13*v, .inr (.inr (.inr (.inr ⟨v, by omega, by omega, by omega, rfl⟩)))⟩
    · exact ⟨a, .inr (.inl ⟨a, hoa, by omega, rfl, rfl, h7⟩)⟩
  obtain ⟨b,hb'⟩ : 2 ∣ a := Nat.dvd_iff_mod_eq_zero.mpr (by omega)
  subst a
  have hdb := odd_dvd_two hd ha
  have hbd := Nat.le_of_dvd (by omega) hdb
  by_cases hob : b % 2 = 1
  · exact ⟨3*b, .inr (.inr (.inl ⟨b, hob, by omega, by omega, rfl⟩))⟩
  obtain ⟨c,hc⟩ : 2 ∣ b := Nat.dvd_iff_mod_eq_zero.mpr (by omega)
  subst b
  have hdc := odd_dvd_two hd hdb
  have hcd := Nat.le_of_dvd (by omega) hdc
  have hoc : c % 2 = 1 := by
    by_contra hn
    obtain ⟨e,he'⟩ : 2 ∣ c := Nat.dvd_iff_mod_eq_zero.mpr (by omega)
    subst c
    have := Nat.le_of_dvd (by omega) (odd_dvd_two hd hdc)
    omega
  exact ⟨7*c, .inr (.inr (.inr (.inl ⟨c, hoc, by omega, by omega, rfl⟩)))⟩

theorem label_odd (hl : Label t x z) (hx : x ≤ N) : z ∈ odds N := by
  rw [mem_odds]
  rcases hl with ⟨_,_⟩ | ⟨u,_,_,_,_,_⟩ | ⟨u,_,_,_,_⟩ |
    ⟨u,_,_,_,_⟩ | ⟨u,_,_,_,_⟩ <;> omega

/-- Order the pair first, so that only one direction of admissibility is needed. -/
theorem label_collision (hx : Label t x z) (hy : Label t y z)
    (hlt : x < y) (hb : 7*y < 104*t) : t ≤ y - x ∧ (y - x) ∣ y := by
  rcases hx with ⟨_,_⟩ | ⟨u,_,_,_,_,_⟩ | ⟨u,_,_,_,_⟩ |
    ⟨u,_,_,_,_⟩ | ⟨u,_,_,_,_⟩ <;>
    rcases hy with ⟨_,_⟩ | ⟨v,_,_,_,_,_⟩ | ⟨v,_,_,_,_⟩ |
      ⟨v,_,_,_,_⟩ | ⟨v,_,_,_,_⟩ <;> try omega
  all_goals
    constructor
    · omega
    · first
      | exact ⟨2, by omega⟩
      | exact ⟨4, by omega⟩
      | exact ⟨8, by omega⟩
      | exact ⟨14, by omega⟩
      | exact ⟨3, by omega⟩
      | exact ⟨7, by omega⟩

/-- This bound counts only vertices outside the free even set. -/
theorem outside_bound (hb : 7*N < 104*t) (hs : S ⊆ Icc 1 N)
    (ha : Admissible t S) (hf : ∀ x ∈ S, ¬Free t x) : S.card ≤ (N + 1) / 2 := by
  have hex : ∀ x : ℕ, ∃ z, x ∈ S → Label t x z := by
    intro x
    by_cases h : x ∈ S
    · obtain ⟨lo,hi⟩ := mem_Icc.mp (hs h)
      obtain ⟨z,hz⟩ := label_exists lo (by omega) (hf x h)
      exact ⟨z,fun _ => hz⟩
    · exact ⟨0,fun j => (h j).elim⟩
  let f := fun x => Classical.choose (hex x)
  have hl : ∀ x ∈ S, Label t x (f x) := fun x => Classical.choose_spec (hex x)
  have hlt : ∀ x ∈ S, ∀ y ∈ S, x < y → f x ≠ f y := by
    intro x hx y hy hxy he
    have h := (mem_Icc.mp (hs hy)).2
    have h1 := hl x hx
    rw [he] at h1
    obtain ⟨hgap,hdiv⟩ := label_collision h1 (hl y hy) hxy (by omega)
    exact ha x hx y hy hgap hdiv
  rw [← odds_card]
  refine card_le_card_of_injOn f (fun x hx => label_odd (hl x hx) (mem_Icc.mp (hs hx)).2) ?_
  intro x hx y hy he
  rcases lt_trichotomy x y with h | h | h
  · exact (hlt x hx y hy h he).elim
  · exact h
  · exact (hlt y hy x hx h he.symm).elim

/-- Lopez's identity holds in this range. -/
theorem threshold_identity (ht : 1 ≤ t) (hb : 7*N < 104*t) :
    maxCard t N = (N + 1) / 2 + best t (freeSet t N) := by
  refine le_antisymm ?_ (lower ht N)
  apply best_le
  intro S hs ha
  let A := S.filter (Free t)
  let B := S.filter (fun x => ¬Free t x)
  have hA : A ⊆ freeSet t N := filter_subset_filter _ hs
  have hB : B ⊆ Icc 1 N := (filter_subset _ _).trans hs
  have h1 : A.card ≤ best t (freeSet t N) := le_best hA (ha.subset (filter_subset _ _))
  have h2 := outside_bound hb hB (ha.subset (filter_subset _ _))
    (fun _ hx => (mem_filter.mp hx).2)
  have h3 : A.card + B.card = S.card := card_filter_add_card_filter_not _
  omega

end Thresholds
