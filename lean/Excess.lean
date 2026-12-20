import Core635
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Nat.Factorization.Basic

/-!
The finite form of Note II, Lemma 4, with constant one.
An independent set injects into a disjoint sum of the odd vertices
and the smooth vertices with Schinzel–Szekeres function at most N.
-/

namespace Thresholds.Profile
open Finset
open scoped Classical

variable {K N t d e x y z : ℕ} {S : Finset ℕ}

/-- Only prime divisors up to K are permitted. -/
def Smooth (K x : ℕ) : Prop := ∀ p : ℕ, Nat.Prime p → p ∣ x → p ≤ K

/-- On 1 ≤ x ≤ N this says precisely L(x) ≤ N, including x = 1. -/
def Dense (N x : ℕ) : Prop := ∀ d : ℕ, d ∣ x → 1 < d → d * d.minFac ≤ N

noncomputable def vertices (K N : ℕ) := (Icc 1 N).filter (Smooth K)
noncomputable def oddVertices (K N : ℕ) := (vertices K N).filter (fun x => x % 2 = 1)
noncomputable def denseVertices (K N : ℕ) := (vertices K N).filter (Dense N)

theorem mem_vertices : x ∈ vertices K N ↔ 1 ≤ x ∧ x ≤ N ∧ Smooth K x := by
  simp only [vertices,mem_filter,mem_Icc,and_assoc]

theorem Smooth.of_dvd (h : Smooth K x) (hdiv : d ∣ x) : Smooth K d :=
  fun p hp hpd => h p hp (hpd.trans hdiv)

/-- The primitive starting points of the lists in Note II. -/
structure Start (N d : ℕ) : Prop where
  large : 1 < d
  fails : N < d * d.minFac
  minimal : ∀ e : ℕ, e ∣ d → 1 < e → N < e * e.minFac → d ≤ e

private theorem find_start (h : ¬ Dense N x) : ∃ d, d ∣ x ∧ Start N d := by
  unfold Dense at h
  push Not at h
  let d := Nat.find h
  obtain ⟨hd,h1,h2⟩ := Nat.find_spec h
  refine ⟨d,hd,h1,h2,fun e he h3 h4 => ?_⟩
  exact Nat.find_min' h ⟨he.trans hd,h3,h4⟩

private theorem Start.chain (hd : Start N d) (he : Start N e) (h : d ∣ e)
    (hx : 0 < e) : d = e :=
  Nat.le_antisymm (Nat.le_of_dvd hx h) (he.minimal d h hd.large hd.fails)

private theorem Start.first (hd : Start N d) (he : Start N e)
    (hxy : 0 < y) (hy : y ≤ N) (hdy : d ∣ y) (hey : e ∣ y)
    (hle : d ≤ e) : d = e := by
  have hd1 := hd.large
  have hs : y / e < d.minFac := by
    apply (Nat.div_lt_iff_lt_mul (by omega : 0 < e)).mpr
    rw [Nat.mul_comm]
    exact lt_of_le_of_lt hy (lt_of_lt_of_le hd.fails (Nat.mul_le_mul_right _ hle))
  have hp := Nat.div_pos (Nat.le_of_dvd hxy hey) (by omega : 0 < e)
  have hc := Nat.coprime_of_lt_minFac hp.ne' hs
  apply hd.chain he _ (by omega)
  apply hc.dvd_of_dvd_mul_right
  rwa [Nat.mul_div_cancel' hey]

/-- Two lists containing the same positive vertex agree. -/
theorem Start.unique (hd : Start N d) (he : Start N e)
    (hp : 0 < y) (hy : y ≤ N) (hdy : d ∣ y) (hey : e ∣ y) : d = e := by
  rcases Nat.le_total d e with h | h
  · exact hd.first he hp hy hdy hey h
  · exact (he.first hd hp hy hey hdy h).symm

private theorem Start.odd_part (hd : Start N d) (h : d % 2 = 0) :
    ∃ u k, u % 2 = 1 ∧ d = 2 ^ k * u ∧ Dense N u := by
  have h1 := hd.large
  obtain ⟨k,u,hu,eq⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : d ≠ 0)
  have odd := Nat.odd_iff.mp hu
  have hu' : u ∣ d := ⟨2 ^ k,eq.trans (Nat.mul_comm _ _)⟩
  have le := Nat.le_of_dvd (by omega : 0 < d) hu'
  refine ⟨u,k,odd,eq,fun e he h2 => ?_⟩
  by_contra! h3
  have := hd.minimal e (he.trans hu') h2 h3
  have := Nat.le_of_dvd (by omega : 0 < u) he
  omega

private theorem Start.dyadic (hd : Start N d) (he : Start N e)
    (hu : ∃ k, d = 2 ^ k * x) (hv : ∃ k, e = 2 ^ k * x) : d = e := by
  obtain ⟨a,rfl⟩ := hu
  obtain ⟨b,rfl⟩ := hv
  rcases Nat.le_total a b with h | h
  · exact hd.chain he (Nat.mul_dvd_mul_right (Nat.pow_dvd_pow 2 h) x)
      (Nat.lt_trans Nat.zero_lt_one he.large)
  · exact (he.chain hd (Nat.mul_dvd_mul_right (Nat.pow_dvd_pow 2 h) x)
      (Nat.lt_trans Nat.zero_lt_one hd.large)).symm

/-- In the first copy keep an odd vertex or use an absent odd predecessor.
In the second copy keep a dense even vertex or use the odd part of an
even singleton. The latter is the step that saves a factor of two. -/
private inductive Ticket (N : ℕ) (S : Finset ℕ) : ℕ → ℕ ⊕ ℕ → Prop
  | keep {x : ℕ} (hx : x ∈ S) : Ticket N S x (.inl x)
  | step {x y d : ℕ} (hd : Start N d) (hp : 0 < y) (hy : y ≤ N)
      (hm : d ∣ y) (h : x = y+d) (absent : y ∉ S) : Ticket N S x (.inl y)
  | even {x : ℕ} (hx : x % 2 = 0) : Ticket N S x (.inr x)
  | part {x u : ℕ} (hd : Start N x) (hu : u % 2 = 1) (h : ∃ k, x = 2^k*u) :
      Ticket N S x (.inr u)

private theorem ticket_unique {z : ℕ ⊕ ℕ} (a : Ticket N S x z) (b : Ticket N S y z) :
    x = y := by
  cases a with
  | keep hx =>
    cases b with
    | keep => rfl
    | step _ _ _ _ _ hn => exact (hn hx).elim
  | step hd hp hy hm h hn =>
    cases b with
    | keep hb => exact (hn hb).elim
    | step he _ _ hem heq _ => rw [h,heq,hd.unique he hp hy hm hem]
  | even hx =>
    cases b with
    | even => rfl
    | part _ hu _ => omega
  | part hd hu h =>
    cases b with
    | even he => omega
    | part he _ h' => exact hd.dyadic he h h'

private theorem predecessor (hd : Start N d) (hm : d ∣ x)
    (hs : x ∈ vertices K N) (hx : x % 2 = 0) (ho : d % 2 = 1)
    (cut : K ≤ 2 ∨ (t-1)*K ≤ N) :
    x-d ∈ oddVertices K N ∧ t ≤ d := by
  obtain ⟨hp,hn,hsm⟩ := mem_vertices.mp hs
  have h1 := hd.large
  have le := Nat.le_of_dvd hp hm
  have p := Nat.minFac_prime (by omega : d ≠ 1)
  have pd := p.two_le
  have hs' := hsm.of_dvd hm
  have up := hs' d.minFac p (Nat.minFac_dvd d)
  have he : x / d < d.minFac := by
    apply (Nat.div_lt_iff_lt_mul (by omega : 0 < d)).mpr
    rw [Nat.mul_comm]
    exact lt_of_le_of_lt hn hd.fails
  have small : Smooth K (x/d - 1) := by
    have hu := Nat.div_pos le (by omega : 0 < d)
    have hne : x/d ≠ 1 := fun h => (by omega : d ≠ x) (Nat.eq_of_dvd_of_div_eq_one hm h)
    intro q _ hq
    have := Nat.le_of_dvd (by omega : 0 < x/d - 1) hq
    omega
  refine ⟨mem_filter.mpr ⟨mem_vertices.mpr ⟨by omega,by omega,?_⟩,by omega⟩,?_⟩
  · intro q hq hdiv
    rw [show x-d = d*(x/d-1) by rw [Nat.mul_sub,Nat.mul_div_cancel' hm,Nat.mul_one]] at hdiv
    exact (hq.dvd_mul.mp hdiv).elim (hs' q hq) (small q hq)
  · rcases cut with h | h
    · have h2 := (Nat.minFac_eq_two_iff d).mp (by omega)
      have := Nat.mod_eq_zero_of_dvd h2
      omega
    by_contra! hlt
    exact hd.fails.not_ge ((Nat.mul_le_mul (by omega : d ≤ t-1) up).trans h)

private theorem ticket_exists (cut : K ≤ 2 ∨ (t-1)*K ≤ N) (ha : Admissible t S)
    (h : x ∈ S) (hs : x ∈ vertices K N) :
    ∃ z ∈ (oddVertices K N).disjSum (denseVertices K N), Ticket N S x z := by
  by_cases odd : x % 2 = 1
  · exact ⟨.inl x,inl_mem_disjSum.mpr (mem_filter.mpr ⟨hs,odd⟩),.keep h⟩
  have even : x % 2 = 0 := by omega
  by_cases good : Dense N x
  · exact ⟨.inr x,inr_mem_disjSum.mpr (mem_filter.mpr ⟨hs,good⟩),.even even⟩
  obtain ⟨d,hm,hd⟩ := find_start good
  obtain ⟨hp,hn,hsm⟩ := mem_vertices.mp hs
  have le := Nat.le_of_dvd hp hm
  by_cases ho : d % 2 = 1
  · obtain ⟨hprev,ht⟩ := predecessor hd hm hs even ho cut
    have hpos := (mem_vertices.mp (mem_filter.mp hprev).1).1
    refine ⟨.inl (x-d),inl_mem_disjSum.mpr hprev,
      .step hd hpos (by omega) (Nat.dvd_sub hm (dvd_refl _)) (by omega) ?_⟩
    intro hy
    exact ha _ hy x h (by omega) (by rwa [show x-(x-d) = d by omega])
  have hd0 : d % 2 = 0 := by omega
  have hf := hd.fails
  rw [(Nat.minFac_eq_two_iff d).mpr (Nat.dvd_of_mod_eq_zero hd0)] at hf
  have eq := Nat.eq_of_dvd_of_lt_two_mul (by omega : x ≠ 0) hm (by omega)
  subst x
  obtain ⟨u,k,hu,he,hg⟩ := hd.odd_part hd0
  have hu' : u ∣ d := ⟨2 ^ k,he.trans (Nat.mul_comm _ _)⟩
  have ule := Nat.le_of_dvd hp hu'
  exact ⟨.inr u,inr_mem_disjSum.mpr (mem_filter.mpr
    ⟨mem_vertices.mpr ⟨by omega,by omega,hsm.of_dvd hu'⟩,hg⟩),.part hd hu ⟨k,he⟩⟩

private theorem odd_lower (ht : 1 ≤ t) (K N : ℕ) :
    (oddVertices K N).card ≤ best t (vertices K N) := by
  refine le_best (filter_subset _ _) ?_
  intro a ha b hb
  have oa := (mem_filter.mp ha).2
  have ob := (mem_filter.mp hb).2
  exact odd_not_adjacent ht (.inl oa) (.inl ob) (.inl oa)

/-- The zero part of Lemma 4. Threshold one and N ≤ K are exactly the
two integer facts needed from s ≤ 1/λ. -/
theorem first_range (h : N ≤ K) :
    best 1 (vertices K N) = (oddVertices K N).card := by
  refine le_antisymm (best_le ?_) (odd_lower (by decide) _ _)
  intro S hs ha
  let f := fun x : ℕ => if x % 2 = 1 then x else x-1
  have step : ∀ x ∈ S, f x ∈ oddVertices K N ∧ f x ≤ x ∧ x ≤ f x + 1 := by
    intro x hx
    obtain ⟨hp,hn,_⟩ := mem_vertices.mp (hs hx)
    have hv : 0 < f x ∧ f x ≤ x ∧ x ≤ f x + 1 ∧ f x % 2 = 1 := by
      unfold f
      split <;> omega
    refine ⟨mem_filter.mpr ⟨mem_vertices.mpr ⟨hv.1,by omega,?_⟩,hv.2.2.2⟩,
      hv.2.1,hv.2.2.1⟩
    intro p _ hdiv
    exact (Nat.le_of_dvd hv.1 hdiv).trans (hv.2.1.trans (hn.trans h))
  refine card_le_card_of_injOn f (fun x hx => (step x hx).1) ?_
  intro x hx y hy he
  have sx := (step x hx).2
  have sy := (step y hy).2
  rcases Nat.lt_trichotomy x y with hlt | eq | hlt
  · exact (ha x hx y hy (by omega) (by rw [show y-x = 1 by omega]; exact one_dvd _)).elim
  · exact eq
  · exact (ha y hy x hx (by omega) (by rw [show x-y = 1 by omega]; exact one_dvd _)).elim

/-- Sharp form of Note II, Lemma 4. For N = floor s and t = ceil (λs)
the cut follows from K = max(2, floor (1/λ)). -/
theorem excess_bound (ht : 1 ≤ t) (cut : K ≤ 2 ∨ (t-1)*K ≤ N) :
    (oddVertices K N).card ≤ best t (vertices K N) ∧
    best t (vertices K N) ≤ (oddVertices K N).card + (denseVertices K N).card := by
  refine ⟨odd_lower ht _ _,best_le ?_⟩
  intro S hs ha
  let T := (oddVertices K N).disjSum (denseVertices K N)
  have ex : ∀ x : ℕ, ∃ z, x ∈ S → z ∈ T ∧ Ticket N S x z := by
    intro x
    by_cases h : x ∈ S
    · obtain ⟨z,hz,h'⟩ := ticket_exists cut ha h (hs h)
      exact ⟨z,fun _ => ⟨hz,h'⟩⟩
    exact ⟨.inl 0,fun j => (h j).elim⟩
  let f := fun x => Classical.choose (ex x)
  have hf : ∀ x ∈ S, f x ∈ T ∧ Ticket N S x (f x) := fun x => Classical.choose_spec (ex x)
  rw [← card_disjSum]
  refine card_le_card_of_injOn f (fun x hx => (hf x hx).1) ?_
  intro x hx y hy he
  exact ticket_unique (he ▸ (hf x hx).2 : Ticket N S x (f y)) (hf y hy).2

/-- For every integer N ≥ 2 the endpoint λ = 1 attains the upper
bound, with a nonempty dense set. Doubling maps the dense set
bijectively onto the even vertices. -/
theorem sharp (hN : 2 ≤ N) :
    0 < (denseVertices 2 N).card ∧
    best N (vertices 2 N) = (oddVertices 2 N).card + (denseVertices 2 N).card := by
  let V := vertices 2 N
  let W := denseVertices 2 N
  have one : 1 ∈ W := by
    refine mem_filter.mpr ⟨mem_vertices.mpr ⟨by decide,by omega,?_⟩,?_⟩
    · intro p hp h
      exact (Nat.le_of_dvd Nat.one_pos h).trans (by decide)
    intro d hd h1
    have := Nat.le_of_dvd Nat.one_pos hd
    omega
  have eq : W.image (fun x => 2*x) = V.filter (fun x => ¬ x % 2 = 1) := by
    ext x
    constructor
    · intro hx
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
      obtain ⟨hv,hd⟩ := mem_filter.mp hy
      obtain ⟨hp,_,hs⟩ := mem_vertices.mp hv
      have le : 2*y ≤ N := by
        by_cases h : y = 1
        · omega
        have h1 := (Nat.minFac_prime h).two_le
        rw [Nat.mul_comm]
        exact (Nat.mul_le_mul_left y h1).trans (hd y (dvd_refl _) (by omega))
      refine mem_filter.mpr ⟨mem_vertices.mpr ⟨by omega,le,?_⟩,by omega⟩
      intro p hprime hdiv
      rcases hprime.dvd_mul.mp hdiv with h | h
      · exact Nat.le_of_dvd (by decide : 0 < 2) h
      exact hs p hprime h
    · intro hx
      obtain ⟨hv,he⟩ := mem_filter.mp hx
      obtain ⟨hp,hn,hs⟩ := mem_vertices.mp hv
      obtain ⟨y,rfl⟩ := Nat.dvd_of_mod_eq_zero (by omega : x % 2 = 0)
      have sm := hs.of_dvd (Nat.dvd_mul_left y 2)
      refine mem_image.mpr ⟨y,mem_filter.mpr
        ⟨mem_vertices.mpr ⟨by omega,by omega,sm⟩,?_⟩,rfl⟩
      intro d hd h1
      have le := Nat.le_of_dvd (by omega : 0 < y) hd
      have bound := (sm.of_dvd hd) d.minFac (Nat.minFac_prime (by omega)) (Nat.minFac_dvd d)
      exact (Nat.mul_le_mul le bound).trans (by omega)
  have size := congrArg Finset.card eq
  rw [card_image_of_injective _ (fun a b (he : 2*a = 2*b) => by omega)] at size
  refine ⟨card_pos.mpr ⟨1,one⟩,le_antisymm (excess_bound (by omega) (.inl (by decide))).2 ?_⟩
  change (V.filter (fun x => x % 2 = 1)).card + W.card ≤ best N V
  rw [size,card_filter_add_card_filter_not]
  refine le_best (Subset.refl _) ?_
  intro a ha b hb hgap
  have := (mem_vertices.mp ha).1
  have := (mem_vertices.mp hb).2
  omega

/-- Note II, Lemma 4, including the floor and ceiling conversions.
The statement applies to the real numbers and to any ordered field
with a floor operation. -/
theorem lemma_four {R : Type} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    [FloorRing R] {r s : R} (hr : 0 < r) (hs : 1 ≤ s) :
    let k := max 2 ⌊1/r⌋₊
    let n := ⌊s⌋₊
    let a := best ⌈r*s⌉₊ (vertices k n)
    let o := (oddVertices k n).card
    o ≤ a ∧ a ≤ o + (denseVertices k n).card ∧ (s ≤ 1/r → a = o) := by
  have sp := lt_of_lt_of_le zero_lt_one hs
  have pos := mul_pos hr sp
  have ht : 1 ≤ ⌈r*s⌉₊ := Nat.ceil_pos.mpr pos
  have cut : max 2 ⌊1/r⌋₊ ≤ 2 ∨ (⌈r*s⌉₊-1) * max 2 ⌊1/r⌋₊ ≤ ⌊s⌋₊ := by
    rcases le_total ⌊1/r⌋₊ 2 with h | h
    · exact .inl (max_le (by decide) h)
    right
    rw [max_eq_right h]
    apply Nat.le_floor
    rw [Nat.cast_mul,Nat.cast_sub ht,Nat.cast_one]
    have h1 := sub_le_iff_le_add.mpr (Nat.ceil_lt_add_one pos.le).le
    have h2 := Nat.floor_le (div_nonneg zero_le_one hr.le)
    refine (mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg _)).trans ?_
    refine (mul_le_mul_of_nonneg_left h2 pos.le).trans ?_
    rw [mul_comm r s,mul_assoc,one_div,mul_inv_cancel₀ hr.ne',mul_one]
  obtain ⟨hl,hu⟩ := excess_bound ht cut
  refine ⟨hl,hu,fun h => ?_⟩
  have h1 : ⌈r*s⌉₊ ≤ 1 := by
    rw [Nat.ceil_le,Nat.cast_one,mul_comm]
    exact (le_div_iff₀ hr).mp h
  have eq : ⌈r*s⌉₊ = 1 := by omega
  rw [eq]
  exact first_range ((Nat.floor_mono h).trans (le_max_right _ _))

end Thresholds.Profile
