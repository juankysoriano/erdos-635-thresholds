import HighEdges

/-!
A matching with precisely one edge for each index. Keep every A edge
unless it is the centre of an isolated BAB path. In that case replace it
by the last B edge, and use the extra index for the first one.
-/

namespace Thresholds
open Finset
open scoped Classical

variable {t x y z u d k j N : ℕ}

def middle (t N k : ℕ) : Prop := ∃ j, tripleB t N j ∧ k = 12*j

def leftEnd : Idx → ℕ
  | .inl k => 32*k
  | .inr (.inl d) => 24*d
  | .inr (.inr j) => 360*j

noncomputable def rightEnd (t N : ℕ) : Idx → ℕ
  | .inl k => if middle t N k then 512*(k/12) else 40*k
  | .inr (.inl d) => 32*d
  | .inr (.inr j) => 480*j

theorem matching_edge {i : Idx} (hi : i ∈ indices t N) :
    upperEdge t N (leftEnd i) (rightEnd t N i) := by
  rcases i with k | d | j
  · rw [mem_A] at hi
    simp only [leftEnd,rightEnd]
    split
    · rename_i h
      obtain ⟨j,⟨⟨h1,h2⟩,_⟩,hj⟩ := h
      exact .inr ⟨16*j, ⟨by omega,by omega⟩, by omega, by omega⟩
    · exact .inl ⟨k,hi,rfl,rfl⟩
  · exact .inr ⟨d,(mem_B.mp hi).1,rfl,rfl⟩
  · obtain ⟨⟨h1,h2⟩,_⟩ := mem_triple.mp hi
    exact .inr ⟨15*j, ⟨by omega,by omega⟩, by simp [leftEnd]; omega, by simp [rightEnd]; omega⟩

theorem matching_left : Set.InjOn leftEnd ↑(indices t N) := by
  intro i hi j hj he
  change i ∈ indices t N at hi
  change j ∈ indices t N at hj
  rcases i with k | d | u <;> rcases j with l | e | v <;>
    simp only [leftEnd, mem_A, mem_B, mem_triple, singleB, tripleB, excluded,
      Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq] at hi hj he ⊢ <;> omega

/-- Separate right endpoints by their arithmetic form. -/
theorem right_forms {i : Idx} (hi : i ∈ indices t N) :
    (∃ k, ¬middle t N k ∧ i = .inl k ∧ rightEnd t N i = 40*k) ∨
    (∃ j, tripleB t N j ∧ i = .inl (12*j) ∧ rightEnd t N i = 512*j) ∨
    (∃ d, singleB t N d ∧ i = .inr (.inl d) ∧ rightEnd t N i = 32*d) ∨
    (∃ j, tripleB t N j ∧ i = .inr (.inr j) ∧ rightEnd t N i = 480*j) := by
  rcases i with k | d | j
  · by_cases h : middle t N k
    · obtain ⟨j,hj,hk⟩ := h
      refine .inr (.inl ⟨j,hj,by rw [hk],?_⟩)
      have hk' : middle t N k := ⟨j,hj,hk⟩
      simp only [rightEnd, hk', ↓reduceIte]
      omega
    · exact .inl ⟨k,h,rfl,by simp [rightEnd,h]⟩
  · exact .inr (.inr (.inl ⟨d,mem_B.mp hi,rfl,rfl⟩))
  · exact .inr (.inr (.inr ⟨j,mem_triple.mp hi,rfl,rfl⟩))

theorem matching_right : Set.InjOn (rightEnd t N) ↑(indices t N) := by
  intro i hi j hj he
  have hc : ∀ a b, ¬middle t N a → tripleB t N b → 40*a ≠ 480*b := by
    intro a b ha hb heq
    exact ha ⟨b,hb,by omega⟩
  rcases right_forms hi with ⟨a,ha,ia,ra⟩ | ⟨a,ha,ia,ra⟩ | ⟨a,ha,ia,ra⟩ | ⟨a,ha,ia,ra⟩ <;>
    rcases right_forms hj with ⟨b,hb,jb,rb⟩ | ⟨b,hb,jb,rb⟩ | ⟨b,hb,jb,rb⟩ | ⟨b,hb,jb,rb⟩ <;>
    rw [ra,rb] at he <;> rw [ia,jb]
  all_goals first
    | exact (hc a b ha hb he).elim
    | exact (hc b a hb ha he.symm).elim
    | simp only [singleB, tripleB, excluded, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq] at ha hb ⊢
      omega

theorem matching_bound (hb : N < 6*t) :
    best t (high t N) ≤ (high t N).card - (indices t N).card := by
  apply best_le
  intro S hs ha
  let f := fun i => if leftEnd i ∈ S then rightEnd t N i else leftEnd i
  have range_f : ∀ i ∈ indices t N, f i ∈ high t N \ S := by
    intro i hi
    obtain ⟨hl,hr,_,_,hgap,hdiv⟩ := upper_properties hb (matching_edge hi)
    dsimp [f]
    split
    · rename_i hin
      exact mem_sdiff.mpr ⟨hr,fun hr' => ha _ hin _ hr' hgap hdiv⟩
    · exact mem_sdiff.mpr ⟨hl,by assumption⟩
  have hinj : Set.InjOn f ↑(indices t N) := by
    intro i hi j hj he
    obtain ⟨_,_,li,ri,_⟩ := upper_properties hb (matching_edge hi)
    obtain ⟨_,_,lj,rj,_⟩ := upper_properties hb (matching_edge hj)
    dsimp [f] at he
    split at he <;> split at he
    · exact matching_right hi hj he
    · omega
    · omega
    · exact matching_left hi hj he
  have hcount := card_le_card_of_injOn f (fun i hi => range_f i hi) hinj
  rw [card_sdiff_of_subset hs] at hcount
  have := card_le_card hs
  omega

end Thresholds
