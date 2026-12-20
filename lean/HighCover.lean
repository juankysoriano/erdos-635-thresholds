import HighMatching

/-!
A cover with at most as many vertices as there are matching edges. Begin
with the low endpoint of each A. A B edge with no A at its low endpoint
requests the high endpoint of the A at its other end. This can force one
more such request. A third would yield a BABAB segment, impossible here.
-/

namespace Thresholds
open Finset
open scoped Classical

variable {t x y z u d k j N : ℕ}

def request (t N d : ℕ) : Prop :=
  edgeB t N d ∧ (¬4 ∣ d ∨ ∃ j, d = 16*j ∧ edgeB t N (15*j) ∧ ¬4 ∣ j)

def useRight (t N k : ℕ) : Prop := ∃ d, request t N d ∧ 4*d = 5*k

noncomputable def cover (t N : ℕ) : Idx → ℕ
  | .inl k => if useRight t N k then 40*k else 32*k
  | .inr (.inl d) => 24*d
  | .inr (.inr j) => 384*j

theorem cover_A (h : edgeA t N k) :
    ∃ i ∈ indices t N, cover t N i = 32*k ∨ cover t N i = 40*k := by
  refine ⟨.inl k, mem_A.mpr h, ?_⟩
  simp only [cover]
  split <;> simp

theorem cover_request (h : request t N d) :
    ∃ i ∈ indices t N, cover t N i = 24*d ∨ cover t N i = 32*d := by
  obtain ⟨a,b⟩ := h.1
  by_cases hf : 5 ∣ d
  · have hh : edgeA t N (4*d/5) := ⟨by omega,by omega⟩
    have hu : useRight t N (4*d/5) := ⟨d,h,by omega⟩
    refine ⟨.inl (4*d/5), mem_A.mpr hh, .inr ?_⟩
    simp only [cover, hu, ↓reduceIte]
    omega
  · rcases h.2 with he | ⟨j,hj,⟨a',b'⟩,hj4⟩
    · exact ⟨.inr (.inl d),mem_B.mpr ⟨h.1,he,hf⟩,.inl rfl⟩
    · have h3 : tripleB t N j := ⟨⟨by omega,by omega⟩,hj4,by omega⟩
      refine ⟨.inr (.inr j),mem_triple.mpr h3,.inl ?_⟩
      simp only [cover]
      omega

theorem cover_B (hb : N < 6*t) (h : edgeB t N d) :
    ∃ i ∈ indices t N, cover t N i = 24*d ∨ cover t N i = 32*d := by
  by_cases hr : request t N d
  · exact cover_request hr
  have hd : 4 ∣ d := by
    by_contra hn
    exact hr ⟨h,.inl hn⟩
  obtain ⟨a,b⟩ := h
  have hA : edgeA t N (3*d/4) := ⟨by omega,by omega⟩
  have hu : ¬useRight t N (3*d/4) := by
    rintro ⟨e,⟨he,hc⟩,heq⟩
    rcases hc with h4 | ⟨j,hj,⟨a',b'⟩,_⟩
    · have hdj : d = 16*(d/16) := by omega
      have hej : 15*(d/16) = e := by omega
      exact hr ⟨⟨a,b⟩,.inr ⟨d/16,hdj,by rw [hej]; exact he,by omega⟩⟩
    · omega
  refine ⟨.inl (3*d/4),mem_A.mpr hA,.inl ?_⟩
  simp only [cover, hu, ↓reduceIte]
  omega

theorem cover_bound (hb : N < 6*t) :
    (high t N).card - (indices t N).card ≤ best t (high t N) := by
  let C := (indices t N).image (cover t N)
  have hc : C.card ≤ (indices t N).card := card_image_le
  have hvalid : Admissible t (high t N \ C) := by
    intro x hx y hy hgap hdiv
    obtain ⟨highX,hnotX⟩ := mem_sdiff.mp hx
    obtain ⟨highY,hnotY⟩ := mem_sdiff.mp hy
    have he : ∃ i ∈ indices t N, cover t N i = x ∨ cover t N i = y := by
      rcases upper_classify hb highX highY hgap hdiv with
        ⟨k,hk,rfl,rfl⟩ | ⟨d,hd,rfl,rfl⟩
      · exact cover_A hk
      · exact cover_B hb hd
    obtain ⟨i,hi,heq⟩ := he
    rcases heq with heq | heq
    · exact hnotX (mem_image.mpr ⟨i,hi,heq⟩)
    · exact hnotY (mem_image.mpr ⟨i,hi,heq⟩)
  have hcard := card_sdiff_add_card_inter (high t N) C
  have hinter := card_le_card (inter_subset_right (s₁ := high t N) (s₂ := C))
  have hl := le_best sdiff_subset hvalid
  omega

/-- A formula with no optimization, using only counts in four short intervals. -/
noncomputable def formula (t N : ℕ) : ℕ :=
  (N + 1) / 2 + (min (N / 2) (t - 1) +
    ((interval t N 2 8).card - ((interval t N 8 40).card +
      ((good t N 6 32).card + (good t N 90 512).card))))

theorem exact_six (ht : 1 ≤ t) (hb : N < 6*t) :
    maxCard t N = formula t N := by
  have hh := le_antisymm (matching_bound hb) (cover_bound hb)
  rw [threshold_identity ht (by omega : 7*N < 104*t), split_free ht, hh, high_card hb]
  simp only [formula,indices,card_disjSum]

end Thresholds
