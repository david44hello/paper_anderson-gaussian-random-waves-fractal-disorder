-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import AndersonRandomWaves.Defs.Model
public import AndersonRandomWaves.Proofs.FrostmanAndDisintegration
public import Mathlib.Topology.MetricSpace.Bounded
public import Mathlib.MeasureTheory.Measure.Restrict
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Unit-Scale Variance-Level Disintegration (Lemma 1.2 Completion)

Completes the unit-scale variance-level disintegration (`exists_unit_variance_disintegration_full`) of Lemma 1.2
(`lem:variancelevels`, Section 1 of the paper) via a 4-step decomposition:

1. `exists_nested_cell_tree`: Christ-type nested Borel partition of `S` at radii
   `r j = 16^{-j} * diam S` constructed via maximal `r_j`-separated finite nets and
   decreasing intersections `K j i = ⋂_{N ≥ j} ⋃_{anc j N w = i} closedBall (center N w) (2 * r N)`
   (no König's lemma needed, just pigeonhole on finite unions!).
2. `cell_condLaw_variance_bounds`: uniform perfection + doubling on the inner ball
   `S ∩ ball (center j i) (r j / 4) ⊆ cell j i ⊆ closedBall (center j i) (2 * r j)`
   gives `c₁ * r_j^2 ≤ Var(ν_{j,i}) ≤ 4 * r_j^2` for a constant `c₁ > 0` depending only on `(μ, S)`.
3. `refine_cell_mixture_to_target`: well-founded recursion using `barycenter_variance_split`
   disintegrates any cell mixture of variance `≥ v' > 0` into finitely many cell mixtures of
   exact variance `v'`, each satisfying `|x - mean| ≤ (64 / √c₁) * √v'` a.s.
4. `exists_unit_variance_disintegration_full`: iterates Step 3 at targets `4^{-k}` (`k = 0, 1, ...`)
   to build `VarianceLevelDisintegration μ 1 C` with `C > 0` depending only on `(μ, S)`.
-/

@[expose] public section

namespace AndersonRandomWaves

open MeasureTheory Set BigOperators Filter Topology
open scoped ENNReal

/-- Nested finite-branching Borel cell tree on compact `S ⊆ ℝ` at scales `r j = 16^{-j} * diam S`. -/
structure NestedCellTree (μ : Measure ℝ) (S : Set ℝ) where
  n : ℕ → ℕ
  n_zero : n 0 = 1
  par : ∀ j : ℕ, Fin (n (j + 1)) → Fin (n j)
  center : ∀ j : ℕ, Fin (n j) → ℝ
  center_mem : ∀ j i, center j i ∈ S
  cell : ∀ j : ℕ, Fin (n j) → Set ℝ
  cell_meas : ∀ j i, MeasurableSet (cell j i)
  cell_zero : ∀ i : Fin (n 0), cell 0 i = S
  cell_sub_supp : ∀ j i, cell j i ⊆ S
  cell_disj : ∀ j (p : Fin (n j)) (c₁ c₂ : Fin (n (j + 1))),
    par j c₁ = p → par j c₂ = p → c₁ ≠ c₂ → Disjoint (cell (j + 1) c₁) (cell (j + 1) c₂)
  cell_union : ∀ j (p : Fin (n j)),
    (⋃ c ∈ Finset.univ.filter (fun c => par j c = p), cell (j + 1) c) = cell j p
  cell_inner : ∀ j (i : Fin (n j)), 1 ≤ j →
    S ∩ Metric.ball (center j i) (((16 : ℝ)⁻¹ ^ j * Metric.diam S) / 4) ⊆ cell j i
  cell_outer : ∀ j (i : Fin (n j)),
    cell j i ⊆ Metric.closedBall (center j i) (2 * ((16 : ℝ)⁻¹ ^ j * Metric.diam S))
  cell_pos : ∀ j (i : Fin (n j)), 0 < μ (cell j i)

/-- Conditional probability measure of `μ` restricted to cell `(j, i)` of `T`. -/
noncomputable def NestedCellTree.condMeasure {μ : Measure ℝ} {S : Set ℝ}
    (T : NestedCellTree μ S) (j : ℕ) (i : Fin (T.n j)) : Measure ℝ :=
  (μ (T.cell j i))⁻¹ • μ.restrict (T.cell j i)

/-- A probability mixture supported on the level-`(j+1)` children of a single level-`j` cell `p`. -/
structure CellChildMixture {μ : Measure ℝ} {S : Set ℝ} (T : NestedCellTree μ S) where
  level : ℕ
  parentCell : Fin (T.n level)
  weights : Fin (T.n (level + 1)) → ℝ
  weights_nonneg : ∀ c, 0 ≤ weights c
  weights_supp : ∀ c, T.par level c ≠ parentCell → weights c = 0
  weights_sum : (∑ c, weights c) = 1

/-- The probability measure of a `CellChildMixture`. -/
noncomputable def CellChildMixture.toMeasure {μ : Measure ℝ} {S : Set ℝ}
    {T : NestedCellTree μ S} (M : CellChildMixture T) : Measure ℝ :=
  ∑ c : Fin (T.n (M.level + 1)), ENNReal.ofReal (M.weights c) • T.condMeasure (M.level + 1) c

/-! ### Private helpers for Step 1 (`exists_nested_cell_tree`) -/

private lemma measure_supp_eq_one {μ : Measure ℝ} {S : Set ℝ}
    (h : FractalDisorderLaw μ S) : μ S = 1 := by
  haveI := h.prob
  have h1 := measure_add_measure_compl (μ := μ) h.compact_supp.isClosed.measurableSet
  rw [h.ae_mem, add_zero, measure_univ] at h1
  exact h1

private lemma restrict_supp_eq_self {μ : Measure ℝ} {S : Set ℝ}
    (h : FractalDisorderLaw μ S) : μ.restrict S = μ := by
  ext A hA
  rw [Measure.restrict_apply hA]
  have h1 := measure_inter_add_diff (μ := μ) A h.compact_supp.isClosed.measurableSet
  have h2 : μ (A \ S) = 0 := measure_mono_null (fun _ hx => hx.2) h.ae_mem
  rw [h2, add_zero] at h1
  exact h1

private lemma exists_maximal_separated {S : Set ℝ} (hcomp : IsCompact S)
    (hS_ne : S.Nonempty) {δ : ℝ} (hδ : 0 < δ) :
    ∃ N : Finset ℝ, N.Nonempty ∧
      (∀ x ∈ N, x ∈ S) ∧
      (∀ x ∈ N, ∀ y ∈ N, x ≠ y → δ ≤ dist x y) ∧
      (∀ x ∈ S, ∃ y ∈ N, dist x y < δ) := by
  classical
  obtain ⟨T, hT⟩ := hcomp.elim_finite_subcover
    (fun x : ℝ => Metric.ball x (δ / 2))
    (fun _ => Metric.isOpen_ball)
    (fun x _ => Set.mem_iUnion.mpr ⟨x, Metric.mem_ball_self (by linarith)⟩)
  have hcard_le : ∀ F : Finset ℝ,
      (∀ x ∈ F, x ∈ S) → (∀ x ∈ F, ∀ y ∈ F, x ≠ y → δ ≤ dist x y) →
      F.card ≤ T.card := by
    intro F hFS hFsep
    let g : ℝ → ℝ := fun x =>
      if hx : ∃ t ∈ T, x ∈ Metric.ball t (δ / 2) then hx.choose else 0
    have hg_mem : ∀ x ∈ F, g x ∈ T ∧ x ∈ Metric.ball (g x) (δ / 2) := by
      intro x hx
      have hxT : ∃ t ∈ T, x ∈ Metric.ball t (δ / 2) := by
        have := hT (hFS x hx)
        simpa only [Set.mem_iUnion, exists_prop] using this
      simp only [g, dif_pos hxT]
      exact hxT.choose_spec
    have hg_inj : Set.InjOn g (F : Set ℝ) := by
      intro x hx y hy hxy
      by_contra hne
      have h1 : dist x (g x) < δ / 2 := Metric.mem_ball.mp (hg_mem x hx).2
      have h2 : dist y (g y) < δ / 2 := Metric.mem_ball.mp (hg_mem y hy).2
      rw [← hxy] at h2
      have h3 : dist x y ≤ dist x (g x) + dist (g x) y := dist_triangle x (g x) y
      rw [dist_comm (g x) y] at h3
      have h4 : δ ≤ dist x y := hFsep x hx y hy hne
      linarith
    calc F.card = (F.image g).card := (Finset.card_image_of_injOn hg_inj).symm
      _ ≤ T.card := Finset.card_le_card (Finset.image_subset_iff.mpr fun x hx => (hg_mem x hx).1)
  let P : ℕ → Prop := fun k => ∃ F : Finset ℝ,
    (∀ x ∈ F, x ∈ S) ∧ (∀ x ∈ F, ∀ y ∈ F, x ≠ y → δ ≤ dist x y) ∧ F.card = k
  let Kset : Finset ℕ := (Finset.range (T.card + 1)).filter P
  have h0K : 0 ∈ Kset :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.zero_lt_succ _),
      ⟨∅, by simp, by simp, rfl⟩⟩
  obtain ⟨kmax, hkmax_mem, hkmax_max⟩ := Finset.exists_max_image Kset id ⟨0, h0K⟩
  obtain ⟨N, hNS, hNsep, hNcard⟩ := (Finset.mem_filter.mp hkmax_mem).2
  have hNmax : ∀ x ∈ S, ∃ y ∈ N, dist x y < δ := by
    intro x hxS
    by_contra hno
    push_neg at hno
    have hx_not_mem : x ∉ N := fun hxN => by
      have := hno x hxN
      rw [dist_self] at this
      linarith
    have hInsS : ∀ z ∈ insert x N, z ∈ S := by
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hzN
      · exact hxS
      · exact hNS z hzN
    have hInsSep : ∀ z₁ ∈ insert x N, ∀ z₂ ∈ insert x N, z₁ ≠ z₂ → δ ≤ dist z₁ z₂ := by
      intro z₁ hz₁ z₂ hz₂ hne
      rcases Finset.mem_insert.mp hz₁ with rfl | hz₁N <;>
      rcases Finset.mem_insert.mp hz₂ with rfl | hz₂N
      · exact (hne rfl).elim
      · exact hno z₂ hz₂N
      · rw [dist_comm]; exact hno z₁ hz₁N
      · exact hNsep z₁ hz₁N z₂ hz₂N hne
    have hInsCard : (insert x N).card = kmax + 1 := by
      rw [Finset.card_insert_eq_ite, if_neg hx_not_mem, hNcard]
    have hle : kmax + 1 ≤ T.card := by
      rw [← hInsCard]
      exact hcard_le (insert x N) hInsS hInsSep
    have hmem : kmax + 1 ∈ Kset :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hle),
        ⟨insert x N, hInsS, hInsSep, hInsCard⟩⟩
    have hge := hkmax_max (kmax + 1) hmem
    simp only [id] at hge
    omega
  have hNne : N.Nonempty := by
    obtain ⟨x₀, hx₀⟩ := hS_ne
    obtain ⟨y, hyN, _⟩ := hNmax x₀ hx₀
    exact ⟨y, hyN⟩
  exact ⟨N, hNne, hNS, hNsep, hNmax⟩

private def treeAnc (n : ℕ → ℕ) (par : ∀ j : ℕ, Fin (n (j + 1)) → Fin (n j))
    (j : ℕ) : ∀ (N : ℕ), j ≤ N → Fin (n N) → Fin (n j)
  | 0, h, w => (Nat.le_zero.mp h) ▸ w
  | N + 1, h, w =>
    if hEq : j = N + 1 then
      hEq ▸ w
    else
      treeAnc n par j N (by omega) (par N w)

private lemma treeAnc_self (n : ℕ → ℕ) (par : ∀ j : ℕ, Fin (n (j + 1)) → Fin (n j))
    (j : ℕ) (w : Fin (n j)) : treeAnc n par j j le_rfl w = w := by
  cases j with
  | zero => rfl
  | succ N => simp [treeAnc]

private lemma treeAnc_succ (n : ℕ → ℕ) (par : ∀ j : ℕ, Fin (n (j + 1)) → Fin (n j))
    (j N : ℕ) (h : j ≤ N) (w : Fin (n (N + 1))) :
    treeAnc n par j (N + 1) (Nat.le_succ_of_le h) w = treeAnc n par j N h (par N w) := by
  have hne : j ≠ N + 1 := by omega
  simp [treeAnc, hne]

private lemma par_treeAnc (n : ℕ → ℕ) (par : ∀ j : ℕ, Fin (n (j + 1)) → Fin (n j))
    (j N : ℕ) (h : j + 1 ≤ N) (w : Fin (n N)) :
    par j (treeAnc n par (j + 1) N h w) = treeAnc n par j N (by omega) w := by
  induction N with
  | zero => omega
  | succ M ih =>
    by_cases hEq : j + 1 = M + 1
    · have hjM : j = M := by omega
      subst hjM
      rw [treeAnc_self, treeAnc_succ n par j j le_rfl, treeAnc_self]
    · have h' : j + 1 ≤ M := by omega
      have h'' : j ≤ M := by omega
      rw [treeAnc_succ n par (j + 1) M h' w, ih h' (par M w),
        ← treeAnc_succ n par j M h'' w]

private def treeF (n : ℕ → ℕ) (par : ∀ j : ℕ, Fin (n (j + 1)) → Fin (n j))
    (center : ∀ j : ℕ, Fin (n j) → ℝ) (D : ℝ)
    (j N : ℕ) (h : j ≤ N) (i : Fin (n j)) : Set ℝ :=
  ⋃ (w : Fin (n N)) (_ : treeAnc n par j N h w = i),
    Metric.closedBall (center N w) (2 * ((16 : ℝ)⁻¹ ^ N * D))

private def treeK (n : ℕ → ℕ) (par : ∀ j : ℕ, Fin (n (j + 1)) → Fin (n j))
    (center : ∀ j : ℕ, Fin (n j) → ℝ) (D : ℝ)
    (j : ℕ) (i : Fin (n j)) : Set ℝ :=
  ⋂ (N : ℕ) (h : j ≤ N), treeF n par center D j N h i

private lemma treeF_self (n : ℕ → ℕ) (par : ∀ j : ℕ, Fin (n (j + 1)) → Fin (n j))
    (center : ∀ j : ℕ, Fin (n j) → ℝ) (D : ℝ) (j : ℕ) (i : Fin (n j)) :
    treeF n par center D j j le_rfl i =
      Metric.closedBall (center j i) (2 * ((16 : ℝ)⁻¹ ^ j * D)) := by
  ext x
  simp only [treeF, Set.mem_iUnion, exists_prop, treeAnc_self]
  constructor
  · rintro ⟨w, rfl, hx⟩; exact hx
  · intro hx; exact ⟨i, rfl, hx⟩

private lemma treeF_isClosed (n : ℕ → ℕ) (par : ∀ j : ℕ, Fin (n (j + 1)) → Fin (n j))
    (center : ∀ j : ℕ, Fin (n j) → ℝ) (D : ℝ) (j N : ℕ) (h : j ≤ N) (i : Fin (n j)) :
    IsClosed (treeF n par center D j N h i) :=
  isClosed_iUnion_of_finite fun _ => isClosed_iUnion_of_finite fun _ => Metric.isClosed_closedBall

private lemma treeK_isClosed (n : ℕ → ℕ) (par : ∀ j : ℕ, Fin (n (j + 1)) → Fin (n j))
    (center : ∀ j : ℕ, Fin (n j) → ℝ) (D : ℝ) (j : ℕ) (i : Fin (n j)) :
    IsClosed (treeK n par center D j i) :=
  isClosed_iInter fun N => isClosed_iInter fun h => treeF_isClosed n par center D j N h i

private lemma treeF_anti_step (n : ℕ → ℕ) (par : ∀ j : ℕ, Fin (n (j + 1)) → Fin (n j))
    (center : ∀ j : ℕ, Fin (n j) → ℝ) (D : ℝ) (hD : 0 < D)
    (hpar_dist : ∀ k (c : Fin (n (k + 1))),
      dist (center (k + 1) c) (center k (par k c)) ≤ (16 : ℝ)⁻¹ ^ k * D)
    (j N : ℕ) (h : j ≤ N) (i : Fin (n j)) :
    treeF n par center D j (N + 1) (Nat.le_succ_of_le h) i ⊆
      treeF n par center D j N h i := by
  intro x hx
  simp only [treeF, Set.mem_iUnion, exists_prop] at hx ⊢
  rcases hx with ⟨w, hanc, hball⟩
  refine ⟨par N w, ?_, ?_⟩
  · rw [← treeAnc_succ n par j N h w]; exact hanc
  · rw [Metric.mem_closedBall] at hball ⊢
    have htri := dist_triangle x (center (N + 1) w) (center N (par N w))
    have hpd := hpar_dist N w
    have hpow : (16 : ℝ)⁻¹ ^ (N + 1) * D = ((16 : ℝ)⁻¹ ^ N * D) / 16 := by
      rw [pow_succ]; ring
    have hrpos : 0 < (16 : ℝ)⁻¹ ^ N * D := mul_pos (pow_pos (by norm_num) N) hD
    linarith

private lemma treeF_anti (n : ℕ → ℕ) (par : ∀ j : ℕ, Fin (n (j + 1)) → Fin (n j))
    (center : ∀ j : ℕ, Fin (n j) → ℝ) (D : ℝ) (hD : 0 < D)
    (hpar_dist : ∀ k (c : Fin (n (k + 1))),
      dist (center (k + 1) c) (center k (par k c)) ≤ (16 : ℝ)⁻¹ ^ k * D)
    (j N₁ N₂ : ℕ) (h₁ : j ≤ N₁) (h₂ : N₁ ≤ N₂) (i : Fin (n j)) :
    treeF n par center D j N₂ (le_trans h₁ h₂) i ⊆ treeF n par center D j N₁ h₁ i := by
  induction h₂ with
  | refl => exact Subset.rfl
  | @step M hM ih =>
    exact (treeF_anti_step n par center D hD hpar_dist j M (le_trans h₁ hM) i).trans ih

private lemma treeF_union_children (n : ℕ → ℕ) (par : ∀ j : ℕ, Fin (n (j + 1)) → Fin (n j))
    (center : ∀ j : ℕ, Fin (n j) → ℝ) (D : ℝ)
    (j N : ℕ) (h : j + 1 ≤ N) (p : Fin (n j)) :
    treeF n par center D j N (by omega) p =
      ⋃ c ∈ Finset.univ.filter (fun c => par j c = p),
        treeF n par center D (j + 1) N h c := by
  ext x
  simp only [treeF, Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and, exists_prop]
  constructor
  · rintro ⟨w, hanc, hball⟩
    refine ⟨treeAnc n par (j + 1) N h w, ?_, w, rfl, hball⟩
    rw [par_treeAnc n par j N h w]
    exact hanc
  · rintro ⟨c, hpc, w, rfl, hball⟩
    refine ⟨w, ?_, hball⟩
    rw [← par_treeAnc n par j N h w]
    exact hpc

private lemma treeK_sub_closedBall (n : ℕ → ℕ) (par : ∀ j : ℕ, Fin (n (j + 1)) → Fin (n j))
    (center : ∀ j : ℕ, Fin (n j) → ℝ) (D : ℝ) (j : ℕ) (i : Fin (n j)) :
    treeK n par center D j i ⊆
      Metric.closedBall (center j i) (2 * ((16 : ℝ)⁻¹ ^ j * D)) := by
  intro x hx
  rw [← treeF_self n par center D j i]
  exact Set.mem_iInter.mp (Set.mem_iInter.mp hx j) le_rfl

private lemma treeK_union_children (n : ℕ → ℕ) (par : ∀ j : ℕ, Fin (n (j + 1)) → Fin (n j))
    (center : ∀ j : ℕ, Fin (n j) → ℝ) (D : ℝ) (hD : 0 < D)
    (hpar_dist : ∀ k (c : Fin (n (k + 1))),
      dist (center (k + 1) c) (center k (par k c)) ≤ (16 : ℝ)⁻¹ ^ k * D)
    (j : ℕ) (p : Fin (n j)) :
    treeK n par center D j p =
      ⋃ c ∈ Finset.univ.filter (fun c => par j c = p),
        treeK n par center D (j + 1) c := by
  ext x
  constructor
  · intro hx
    let Cp : Finset (Fin (n (j + 1))) := Finset.univ.filter (fun c => par j c = p)
    have hstep : ∀ k : ℕ, ∃ c ∈ Cp,
        x ∈ treeF n par center D (j + 1) (j + 1 + k) (by omega) c := by
      intro k
      have hxF : x ∈ treeF n par center D j (j + 1 + k) (by omega) p :=
        Set.mem_iInter.mp (Set.mem_iInter.mp hx (j + 1 + k)) (by omega)
      rw [treeF_union_children n par center D j (j + 1 + k) (by omega) p] at hxF
      simpa only [Set.mem_iUnion, exists_prop] using hxF
    choose f hf_mem hf_x using hstep
    have hpigeon : ∃ c ∈ Cp, ∀ M : ℕ, ∃ k ≥ M, f k = c := by
      by_contra hno
      push_neg at hno
      have hno' : ∀ c : Fin (n (j + 1)), ∃ M : ℕ, c ∈ Cp → ∀ k ≥ M, f k ≠ c := by
        intro c
        by_cases hc : c ∈ Cp
        · obtain ⟨M, hM⟩ := hno c hc
          exact ⟨M, fun _ => hM⟩
        · exact ⟨0, fun h => (hc h).elim⟩
      choose N hN using hno'
      let M : ℕ := Cp.sup N
      have hle : N (f M) ≤ M := Finset.le_sup (f := N) (hf_mem M)
      exact hN (f M) (hf_mem M) M hle rfl
    obtain ⟨c, hc_mem, hc_inf⟩ := hpigeon
    refine Set.mem_iUnion₂.mpr ⟨c, hc_mem, ?_⟩
    rw [treeK, Set.mem_iInter]
    intro N
    rw [Set.mem_iInter]
    intro hN
    obtain ⟨k, hk_ge, hfk⟩ := hc_inf (N - (j + 1))
    have hleN : N ≤ j + 1 + k := by omega
    have hxk : x ∈ treeF n par center D (j + 1) (j + 1 + k) (by omega) c := by
      rw [← hfk]; exact hf_x k
    exact treeF_anti n par center D hD hpar_dist (j + 1) N (j + 1 + k) hN hleN c hxk
  · intro hx
    obtain ⟨c, hc_mem, hxc⟩ := Set.mem_iUnion₂.mp hx
    rw [treeK, Set.mem_iInter]
    intro N
    rw [Set.mem_iInter]
    intro hN
    by_cases hEq : N = j
    · subst N
      have hx1 : x ∈ treeF n par center D (j + 1) (j + 1) le_rfl c :=
        Set.mem_iInter.mp (Set.mem_iInter.mp hxc (j + 1)) le_rfl
      have hx2 : x ∈ treeF n par center D j (j + 1) (Nat.le_succ j) p := by
        rw [treeF_union_children n par center D j (j + 1) le_rfl p]
        exact Set.mem_iUnion₂.mpr ⟨c, hc_mem, hx1⟩
      exact treeF_anti_step n par center D hD hpar_dist j j le_rfl p hx2
    · have hN1 : j + 1 ≤ N := by omega
      have hx1 : x ∈ treeF n par center D (j + 1) N hN1 c :=
        Set.mem_iInter.mp (Set.mem_iInter.mp hxc N) hN1
      rw [treeF_union_children n par center D j N hN1 p]
      exact Set.mem_iUnion₂.mpr ⟨c, hc_mem, hx1⟩

private lemma treeK_exclusive (n : ℕ → ℕ) (par : ∀ j : ℕ, Fin (n (j + 1)) → Fin (n j))
    (center : ∀ j : ℕ, Fin (n j) → ℝ) (D : ℝ) (hD : 0 < D)
    (j : ℕ) (hj : 1 ≤ j)
    (hsep : ∀ i₁ i₂ : Fin (n j), i₁ ≠ i₂ → (16 : ℝ)⁻¹ ^ j * D ≤ dist (center j i₁) (center j i₂))
    (hpar_min : ∀ (c : Fin (n (j + 1))) (q : Fin (n j)),
      dist (center (j + 1) c) (center j (par j c)) ≤ dist (center (j + 1) c) (center j q))
    {x : ℝ} {i i' : Fin (n j)}
    (hx_ball : x ∈ Metric.ball (center j i) (((16 : ℝ)⁻¹ ^ j * D) / 4))
    (hx_K : x ∈ treeK n par center D j i') : i' = i := by
  by_contra hne
  have hxF : x ∈ treeF n par center D j (j + 1) (Nat.le_succ j) i' :=
    Set.mem_iInter.mp (Set.mem_iInter.mp hx_K (j + 1)) (Nat.le_succ j)
  simp only [treeF, Set.mem_iUnion, exists_prop] at hxF
  rcases hxF with ⟨c, hanc, hxc⟩
  rw [treeAnc_succ n par j j le_rfl c, treeAnc_self] at hanc
  have hdist_xc : dist x (center (j + 1) c) ≤ 2 * ((16 : ℝ)⁻¹ ^ (j + 1) * D) :=
    Metric.mem_closedBall.mp hxc
  have hdist_xi : dist x (center j i) < ((16 : ℝ)⁻¹ ^ j * D) / 4 :=
    Metric.mem_ball.mp hx_ball
  have htri1 : dist (center (j + 1) c) (center j i) ≤
      dist (center (j + 1) c) x + dist x (center j i) :=
    dist_triangle (center (j + 1) c) x (center j i)
  rw [dist_comm (center (j + 1) c) x] at htri1
  have hmin : dist (center (j + 1) c) (center j i') ≤ dist (center (j + 1) c) (center j i) := by
    rw [← hanc]; exact hpar_min c i
  have htri2 : dist (center j i') (center j i) ≤
      dist (center j i') (center (j + 1) c) + dist (center (j + 1) c) (center j i) :=
    dist_triangle (center j i') (center (j + 1) c) (center j i)
  rw [dist_comm (center j i') (center (j + 1) c)] at htri2
  have hsep_ii : (16 : ℝ)⁻¹ ^ j * D ≤ dist (center j i') (center j i) := hsep i' i hne
  have hpow : 2 * ((16 : ℝ)⁻¹ ^ (j + 1) * D) = ((16 : ℝ)⁻¹ ^ j * D) / 8 := by
    rw [pow_succ]; ring
  have hrpos : 0 < (16 : ℝ)⁻¹ ^ j * D := mul_pos (pow_pos (by norm_num) j) hD
  linarith

private def treeCell (n : ℕ → ℕ) (par : ∀ j : ℕ, Fin (n (j + 1)) → Fin (n j))
    (center : ∀ j : ℕ, Fin (n j) → ℝ) (S : Set ℝ) (D : ℝ) :
    ∀ j : ℕ, Fin (n j) → Set ℝ
  | 0, _ => S
  | j + 1, c =>
    (treeCell n par center S D j (par j c) ∩ treeK n par center D (j + 1) c) \
      ⋃ c' ∈ Finset.univ.filter (fun c' : Fin (n (j + 1)) => par j c' = par j c ∧ c' < c),
        treeK n par center D (j + 1) c'

private lemma treeCell_meas (n : ℕ → ℕ) (par : ∀ j : ℕ, Fin (n (j + 1)) → Fin (n j))
    (center : ∀ j : ℕ, Fin (n j) → ℝ) (S : Set ℝ) (D : ℝ) (hS_meas : MeasurableSet S) :
    ∀ j (i : Fin (n j)), MeasurableSet (treeCell n par center S D j i)
  | 0, _ => hS_meas
  | j + 1, c => by
    refine ((treeCell_meas n par center S D hS_meas j (par j c)).inter
      (treeK_isClosed n par center D (j + 1) c).measurableSet).diff ?_
    refine MeasurableSet.biUnion (Finset.countable_toSet _) fun c' _ =>
      (treeK_isClosed n par center D (j + 1) c').measurableSet

private lemma treeCell_sub_supp (n : ℕ → ℕ) (par : ∀ j : ℕ, Fin (n (j + 1)) → Fin (n j))
    (center : ∀ j : ℕ, Fin (n j) → ℝ) (S : Set ℝ) (D : ℝ) :
    ∀ j (i : Fin (n j)), treeCell n par center S D j i ⊆ S
  | 0, _ => Subset.rfl
  | j + 1, c => fun _ hx => treeCell_sub_supp n par center S D j (par j c) hx.1.1

private lemma treeCell_sub_K (n : ℕ → ℕ) (par : ∀ j : ℕ, Fin (n (j + 1)) → Fin (n j))
    (center : ∀ j : ℕ, Fin (n j) → ℝ) (S : Set ℝ) (D : ℝ)
    (hS_K0 : ∀ i : Fin (n 0), S ⊆ treeK n par center D 0 i) :
    ∀ j (i : Fin (n j)), treeCell n par center S D j i ⊆ treeK n par center D j i
  | 0, i => hS_K0 i
  | j + 1, _ => fun _ hx => hx.1.2

private lemma treeCell_disj (n : ℕ → ℕ) (par : ∀ j : ℕ, Fin (n (j + 1)) → Fin (n j))
    (center : ∀ j : ℕ, Fin (n j) → ℝ) (S : Set ℝ) (D : ℝ)
    (j : ℕ) (p : Fin (n j)) (c₁ c₂ : Fin (n (j + 1)))
    (h₁ : par j c₁ = p) (h₂ : par j c₂ = p) (hne : c₁ ≠ c₂) :
    Disjoint (treeCell n par center S D (j + 1) c₁)
      (treeCell n par center S D (j + 1) c₂) := by
  rw [Set.disjoint_left]
  intro x hx₁ hx₂
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · apply hx₂.2
    refine Set.mem_iUnion₂.mpr ⟨c₁, ?_, hx₁.1.2⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ c₁, h₁.trans h₂.symm, hlt⟩
  · apply hx₁.2
    refine Set.mem_iUnion₂.mpr ⟨c₂, ?_, hx₂.1.2⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ c₂, h₂.trans h₁.symm, hlt⟩

private lemma treeCell_union (n : ℕ → ℕ) (par : ∀ j : ℕ, Fin (n (j + 1)) → Fin (n j))
    (center : ∀ j : ℕ, Fin (n j) → ℝ) (S : Set ℝ) (D : ℝ) (hD : 0 < D)
    (hS_K0 : ∀ i : Fin (n 0), S ⊆ treeK n par center D 0 i)
    (hpar_dist : ∀ k (c : Fin (n (k + 1))),
      dist (center (k + 1) c) (center k (par k c)) ≤ (16 : ℝ)⁻¹ ^ k * D)
    (j : ℕ) (p : Fin (n j)) :
    (⋃ c ∈ Finset.univ.filter (fun c => par j c = p),
      treeCell n par center S D (j + 1) c) = treeCell n par center S D j p := by
  classical
  ext x
  constructor
  · intro hx
    obtain ⟨c, hc, hxc⟩ := Set.mem_iUnion₂.mp hx
    have hpar : par j c = p := (Finset.mem_filter.mp hc).2
    rw [← hpar]
    exact hxc.1.1
  · intro hx
    have hxK : x ∈ treeK n par center D j p := treeCell_sub_K n par center S D hS_K0 j p hx
    rw [treeK_union_children n par center D hD hpar_dist j p] at hxK
    obtain ⟨c₀, hc₀_mem, hc₀_K⟩ := Set.mem_iUnion₂.mp hxK
    have hc₀_par : par j c₀ = p := (Finset.mem_filter.mp hc₀_mem).2
    let A : Finset (Fin (n (j + 1))) :=
      Finset.univ.filter (fun c => par j c = p ∧ x ∈ treeK n par center D (j + 1) c)
    have hA : A.Nonempty := ⟨c₀, Finset.mem_filter.mpr ⟨Finset.mem_univ c₀, hc₀_par, hc₀_K⟩⟩
    let c := A.min' hA
    have hc_in : c ∈ A := Finset.min'_mem A hA
    have hc_prop := (Finset.mem_filter.mp hc_in).2
    refine Set.mem_iUnion₂.mpr ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ c, hc_prop.1⟩, ?_⟩
    refine ⟨⟨?_, hc_prop.2⟩, ?_⟩
    · rw [hc_prop.1]; exact hx
    · intro hbad
      obtain ⟨c', hc'_mem, hc'_K⟩ := Set.mem_iUnion₂.mp hbad
      have hc'_prop := (Finset.mem_filter.mp hc'_mem).2
      have hc'_in_A : c' ∈ A :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ c', hc'_prop.1.trans hc_prop.1, hc'_K⟩
      have hle : c ≤ c' := Finset.min'_le A c' hc'_in_A
      exact not_lt_of_ge hle hc'_prop.2

private lemma treeCell_partition_S (n : ℕ → ℕ) (par : ∀ j : ℕ, Fin (n (j + 1)) → Fin (n j))
    (center : ∀ j : ℕ, Fin (n j) → ℝ) (S : Set ℝ) (D : ℝ) (hD : 0 < D)
    (hn0 : 0 < n 0)
    (hS_K0 : ∀ i : Fin (n 0), S ⊆ treeK n par center D 0 i)
    (hpar_dist : ∀ k (c : Fin (n (k + 1))),
      dist (center (k + 1) c) (center k (par k c)) ≤ (16 : ℝ)⁻¹ ^ k * D) :
    ∀ j : ℕ, (⋃ i : Fin (n j), treeCell n par center S D j i) = S
  | 0 => by
    ext x
    simp only [Set.mem_iUnion, treeCell]
    exact ⟨fun ⟨_, hx⟩ => hx, fun hx => ⟨⟨0, hn0⟩, hx⟩⟩
  | j + 1 => by
    have ih := treeCell_partition_S n par center S D hD hn0 hS_K0 hpar_dist j
    ext x
    constructor
    · intro hx
      obtain ⟨c, hxc⟩ := Set.mem_iUnion.mp hx
      rw [← ih]
      refine Set.mem_iUnion.mpr ⟨par j c, ?_⟩
      rw [← treeCell_union n par center S D hD hS_K0 hpar_dist j (par j c)]
      exact Set.mem_iUnion₂.mpr ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ c, rfl⟩, hxc⟩
    · intro hx
      rw [← ih] at hx
      obtain ⟨p, hxp⟩ := Set.mem_iUnion.mp hx
      rw [← treeCell_union n par center S D hD hS_K0 hpar_dist j p] at hxp
      obtain ⟨c, _, hxc⟩ := Set.mem_iUnion₂.mp hxp
      exact Set.mem_iUnion.mpr ⟨c, hxc⟩

/-- Step 1: Every `FractalDisorderLaw μ S` admits a `NestedCellTree μ S`. -/
theorem exists_nested_cell_tree {μ : Measure ℝ} {S : Set ℝ}
    (h : FractalDisorderLaw μ S) : Nonempty (NestedCellTree μ S) := by
  haveI := h.prob
  have hS_ne : S.Nonempty := by
    by_contra hne
    have hemp : S = ∅ := by
      ext x
      exact ⟨fun hx => False.elim (hne ⟨x, hx⟩), False.elim⟩
    have hd := h.diam_pos
    rw [hemp, Metric.diam_empty] at hd
    exact lt_irrefl 0 hd
  obtain ⟨x₀, hx₀⟩ := hS_ne
  have hnet : ∀ j : ℕ, ∃ N : Finset ℝ,
      N.Nonempty ∧
      (∀ x ∈ N, x ∈ S) ∧
      (j = 0 → N.card = 1) ∧
      (1 ≤ j → ∀ x ∈ N, ∀ y ∈ N, x ≠ y → (16 : ℝ)⁻¹ ^ j * Metric.diam S ≤ dist x y) ∧
      (∀ x ∈ S, ∃ y ∈ N, dist x y ≤ (16 : ℝ)⁻¹ ^ j * Metric.diam S) := by
    intro j
    cases j with
    | zero =>
      refine ⟨{x₀}, Finset.singleton_nonempty x₀, ?_, by simp, by omega, ?_⟩
      · intro x hx
        rw [Finset.mem_singleton.mp hx]
        exact hx₀
      · intro x hx
        refine ⟨x₀, Finset.mem_singleton_self x₀, ?_⟩
        simp only [pow_zero, one_mul]
        exact Metric.dist_le_diam_of_mem h.compact_supp.isBounded hx hx₀
    | succ j =>
      have hδ : 0 < (16 : ℝ)⁻¹ ^ (j + 1) * Metric.diam S :=
        mul_pos (pow_pos (by norm_num) _) h.diam_pos
      obtain ⟨N, hNne, hNS, hNsep, hNmax⟩ :=
        exists_maximal_separated h.compact_supp ⟨x₀, hx₀⟩ hδ
      exact ⟨N, hNne, hNS, by omega, fun _ => hNsep,
        fun x hx => let ⟨y, hy, hlt⟩ := hNmax x hx; ⟨y, hy, le_of_lt hlt⟩⟩
  choose net hnet_ne hnet_S hnet_zero hnet_sep hnet_cov using hnet
  let n : ℕ → ℕ := fun j => (net j).card
  have hn_zero : n 0 = 1 := hnet_zero 0 rfl
  have hn_pos : ∀ j, 0 < n j := fun j => Finset.card_pos.mpr (hnet_ne j)
  let e : ∀ j, Fin (n j) ≃ {x // x ∈ net j} :=
    fun j => (Fintype.equivFinOfCardEq (Fintype.card_coe (net j))).symm
  let center : ∀ j, Fin (n j) → ℝ := fun j i => (e j i).1
  have hcenter_net : ∀ j i, center j i ∈ net j := fun j i => (e j i).2
  have hcenter_mem : ∀ j i, center j i ∈ S := fun j i => hnet_S j _ (hcenter_net j i)
  have hcenter_inj : ∀ j, Function.Injective (center j) :=
    fun j => Subtype.val_injective.comp (e j).injective
  have hcenter_cov : ∀ j, ∀ x ∈ S, ∃ i : Fin (n j),
      dist x (center j i) ≤ (16 : ℝ)⁻¹ ^ j * Metric.diam S := by
    intro j x hx
    obtain ⟨y, hy, hdist⟩ := hnet_cov j x hx
    refine ⟨(e j).symm ⟨y, hy⟩, ?_⟩
    simpa only [center, Equiv.apply_symm_apply] using hdist
  have hcenter_sep : ∀ j, 1 ≤ j → ∀ i₁ i₂ : Fin (n j), i₁ ≠ i₂ →
      (16 : ℝ)⁻¹ ^ j * Metric.diam S ≤ dist (center j i₁) (center j i₂) :=
    fun j hj i₁ i₂ hne =>
      hnet_sep j hj _ (hcenter_net j i₁) _ (hcenter_net j i₂) ((hcenter_inj j).ne hne)
  have hpar_ex : ∀ j (c : Fin (n (j + 1))), ∃ p : Fin (n j),
      ∀ q : Fin (n j), dist (center (j + 1) c) (center j p) ≤
        dist (center (j + 1) c) (center j q) := by
    intro j c
    obtain ⟨p, _, hp⟩ := Finset.exists_min_image Finset.univ
      (fun q : Fin (n j) => dist (center (j + 1) c) (center j q))
      ⟨⟨0, hn_pos j⟩, Finset.mem_univ _⟩
    exact ⟨p, fun q => hp q (Finset.mem_univ q)⟩
  choose par hpar_min using hpar_ex
  have hpar_dist : ∀ j (c : Fin (n (j + 1))),
      dist (center (j + 1) c) (center j (par j c)) ≤ (16 : ℝ)⁻¹ ^ j * Metric.diam S := by
    intro j c
    obtain ⟨q, hq⟩ := hcenter_cov j (center (j + 1) c) (hcenter_mem (j + 1) c)
    exact (hpar_min j c q).trans hq
  have hS_K0 : ∀ i : Fin (n 0), S ⊆ treeK n par center (Metric.diam S) 0 i := by
    intro i x hx
    rw [treeK, Set.mem_iInter]
    intro N
    rw [Set.mem_iInter]
    intro hN
    obtain ⟨w, hw⟩ := hcenter_cov N x hx
    simp only [treeF, Set.mem_iUnion, exists_prop]
    refine ⟨w, ?_, ?_⟩
    · apply Fin.ext
      have h1 : (treeAnc n par 0 N hN w).val < 1 := by
        rw [← hn_zero]; exact (treeAnc n par 0 N hN w).isLt
      have h2 : i.val < 1 := by rw [← hn_zero]; exact i.isLt
      omega
    · rw [Metric.mem_closedBall]
      have hrpos : 0 < (16 : ℝ)⁻¹ ^ N * Metric.diam S :=
        mul_pos (pow_pos (by norm_num) N) h.diam_pos
      linarith
  have hcell_inner : ∀ j (i : Fin (n j)), 1 ≤ j →
      S ∩ Metric.ball (center j i) (((16 : ℝ)⁻¹ ^ j * Metric.diam S) / 4) ⊆
        treeCell n par center S (Metric.diam S) j i := by
    intro j i hj x hx
    have hpart := treeCell_partition_S n par center S (Metric.diam S) h.diam_pos
      (hn_pos 0) hS_K0 hpar_dist j
    have hxU : x ∈ ⋃ i' : Fin (n j), treeCell n par center S (Metric.diam S) j i' := by
      rw [hpart]; exact hx.1
    obtain ⟨i', hxi'⟩ := Set.mem_iUnion.mp hxU
    have hxK : x ∈ treeK n par center (Metric.diam S) j i' :=
      treeCell_sub_K n par center S (Metric.diam S) hS_K0 j i' hxi'
    have heq : i' = i := treeK_exclusive n par center (Metric.diam S) h.diam_pos j hj
      (hcenter_sep j hj) (hpar_min j) hx.2 hxK
    rwa [← heq]
  have hcell_pos : ∀ j (i : Fin (n j)),
      0 < μ (treeCell n par center S (Metric.diam S) j i) := by
    intro j i
    cases j with
    | zero =>
      change 0 < μ S
      rw [measure_supp_eq_one h]
      exact zero_lt_one
    | succ j =>
      let B := Metric.ball (center (j + 1) i) (((16 : ℝ)⁻¹ ^ (j + 1) * Metric.diam S) / 4)
      have hrpos : 0 < ((16 : ℝ)⁻¹ ^ (j + 1) * Metric.diam S) / 4 := by
        have := h.diam_pos; positivity
      have hBpos : 0 < μ B := h.pos_on_supp (center (j + 1) i) (hcenter_mem (j + 1) i) _ hrpos
      have hcov : B ⊆ (S ∩ B) ∪ Sᶜ := fun z hz => by
        by_cases hzS : z ∈ S
        · exact Or.inl ⟨hzS, hz⟩
        · exact Or.inr hzS
      have hB_le : μ B ≤ μ (S ∩ B) := by
        calc μ B ≤ μ ((S ∩ B) ∪ Sᶜ) := measure_mono hcov
          _ ≤ μ (S ∩ B) + μ Sᶜ := measure_union_le _ _
          _ = μ (S ∩ B) := by rw [h.ae_mem, add_zero]
      have hSB_le : μ (S ∩ B) ≤ μ (treeCell n par center S (Metric.diam S) (j + 1) i) :=
        measure_mono (hcell_inner (j + 1) i (Nat.succ_le_succ (Nat.zero_le j)))
      exact lt_of_lt_of_le hBpos (hB_le.trans hSB_le)
  exact ⟨{
    n := n
    n_zero := hn_zero
    par := par
    center := center
    center_mem := hcenter_mem
    cell := treeCell n par center S (Metric.diam S)
    cell_meas := treeCell_meas n par center S (Metric.diam S) h.compact_supp.isClosed.measurableSet
    cell_zero := fun _ => rfl
    cell_sub_supp := treeCell_sub_supp n par center S (Metric.diam S)
    cell_disj := treeCell_disj n par center S (Metric.diam S)
    cell_union := treeCell_union n par center S (Metric.diam S) h.diam_pos hS_K0 hpar_dist
    cell_inner := hcell_inner
    cell_outer := fun j i =>
      (treeCell_sub_K n par center S (Metric.diam S) hS_K0 j i).trans
        (treeK_sub_closedBall n par center (Metric.diam S) j i)
    cell_pos := hcell_pos
  }⟩

/-! ### Private helpers for Step 2 (`cell_condLaw_variance_bounds`) -/

private lemma nat_le_two_pow (n : ℕ) : (1 : ℝ) ≤ (2 : ℝ) ^ n ∧ (n : ℝ) ≤ (2 : ℝ) ^ n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    push_cast
    rw [pow_succ]
    exact ⟨by nlinarith, by nlinarith⟩

private lemma inv_sixteen_pow_le_one (j : ℕ) : (16 : ℝ)⁻¹ ^ j ≤ 1 := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ]
    have hnn : (0 : ℝ) ≤ (16 : ℝ)⁻¹ ^ j := by positivity
    nlinarith

private lemma doubling_iter' {μ : Measure ℝ} {S : Set ℝ} {C : ℝ}
    (hC : IsDoublingOn μ S C) {y : ℝ} (hy : y ∈ S) {ρ : ℝ} (hρ : 0 < ρ) :
    ∀ k : ℕ, μ (Metric.ball y ((2 : ℝ) ^ k * ρ)) ≤ (ENNReal.ofReal C) ^ k * μ (Metric.ball y ρ)
  | 0 => by simp
  | k + 1 => by
    have hpos : 0 < (2 : ℝ) ^ k * ρ := mul_pos (pow_pos (by norm_num) k) hρ
    have h1 : (2 : ℝ) ^ (k + 1) * ρ = 2 * ((2 : ℝ) ^ k * ρ) := by ring
    rw [h1, pow_succ', mul_assoc]
    exact (hC.2 y hy ((2 : ℝ) ^ k * ρ) hpos).trans
      (by gcongr; exact doubling_iter' hC hy hρ k)

private lemma condMeasure_isProb {μ : Measure ℝ} {S : Set ℝ}
    (h : FractalDisorderLaw μ S) (T : NestedCellTree μ S) (j : ℕ) (i : Fin (T.n j)) :
    IsProbabilityMeasure (T.condMeasure j i) := by
  haveI := h.prob
  refine ⟨?_⟩
  rw [NestedCellTree.condMeasure, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply_univ]
  exact ENNReal.inv_mul_cancel (ne_of_gt (T.cell_pos j i)) (measure_ne_top μ _)

private lemma condMeasure_ae_mem_cell {μ : Measure ℝ} {S : Set ℝ}
    (T : NestedCellTree μ S) (j : ℕ) (i : Fin (T.n j)) :
    ∀ᵐ x ∂(T.condMeasure j i), x ∈ T.cell j i := by
  rw [ae_iff]
  change (T.condMeasure j i) (T.cell j i)ᶜ = 0
  rw [NestedCellTree.condMeasure, Measure.smul_apply, smul_eq_mul,
    Measure.restrict_apply (T.cell_meas j i).compl, Set.compl_inter_self,
    measure_empty, mul_zero]

private lemma integrable_of_ae_abs_le' {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {R : ℝ} (hR : ∀ᵐ x ∂ν, |x| ≤ R) :
    Integrable (fun x : ℝ => x) ν ∧ Integrable (fun x : ℝ => x ^ 2) ν := by
  refine ⟨?_, ?_⟩
  · refine (integrable_const R).mono' continuous_id.aestronglyMeasurable ?_
    filter_upwards [hR] with x hx
    simpa [Real.norm_eq_abs] using hx
  · refine (integrable_const (R ^ 2)).mono' (continuous_pow 2).aestronglyMeasurable ?_
    filter_upwards [hR] with x hx
    have hR0 : 0 ≤ R := le_trans (abs_nonneg x) hx
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg x), ← sq_abs]
    nlinarith [abs_nonneg x]

private lemma integrable_sub_sq' {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (h1 : Integrable (fun x : ℝ => x) ν) (h2 : Integrable (fun x : ℝ => x ^ 2) ν) (c : ℝ) :
    Integrable (fun x : ℝ => (x - c) ^ 2) ν := by
  have heq : (fun x : ℝ => (x - c) ^ 2) = fun x => x ^ 2 - (2 * c) * x + c ^ 2 := by
    ext x; ring
  rw [heq]
  exact (h2.sub (h1.const_mul (2 * c))).add (integrable_const (c ^ 2))

private lemma integral_sq_sub_shift {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (h1 : Integrable (fun x : ℝ => x) ν) (h2 : Integrable (fun x : ℝ => x ^ 2) ν) (a : ℝ) :
    let m := ∫ x : ℝ, x ∂ν
    (∫ x : ℝ, (x - a) ^ 2 ∂ν) = (∫ x : ℝ, (x - m) ^ 2 ∂ν) + (m - a) ^ 2 := by
  intro m
  have heq : (fun x : ℝ => (x - a) ^ 2) =
      fun x => (x - m) ^ 2 + (2 * (m - a)) * (x - m) + (m - a) ^ 2 := by
    ext x; ring
  rw [heq]
  have hxm : Integrable (fun x : ℝ => x - m) ν := h1.sub (integrable_const m)
  have hxm_mul : Integrable (fun x : ℝ => (2 * (m - a)) * (x - m)) ν :=
    hxm.const_mul (2 * (m - a))
  have hxm2 : Integrable (fun x : ℝ => (x - m) ^ 2) ν := integrable_sub_sq' h1 h2 m
  have hsum : Integrable (fun x : ℝ => (x - m) ^ 2 + (2 * (m - a)) * (x - m)) ν :=
    hxm2.add hxm_mul
  rw [integral_add hsum (integrable_const _),
    integral_add hxm2 hxm_mul,
    integral_const_mul, integral_sub h1 (integrable_const m),
    integral_const, integral_const]
  simp [measureReal_def, measure_univ, m]

private lemma condMeasure_zero_eq {μ : Measure ℝ} {S : Set ℝ}
    (h : FractalDisorderLaw μ S) (T : NestedCellTree μ S) (i : Fin (T.n 0)) :
    T.condMeasure 0 i = μ := by
  rw [NestedCellTree.condMeasure, T.cell_zero i, measure_supp_eq_one h, inv_one, one_smul,
    restrict_supp_eq_self h]

/-- Step 2: Uniform lower and upper variance bounds for all cell conditional measures of `T`:
there exists `c₁ > 0` depending only on `(μ, S)` such that every cell `(j, i)` satisfies
`c₁ * r_j^2 ≤ Var(ν_{j,i}) ≤ 4 * r_j^2` where `r_j = 16^{-j} * diam S`. -/
theorem cell_condLaw_variance_bounds {μ : Measure ℝ} {S : Set ℝ}
    (h : FractalDisorderLaw μ S) (T : NestedCellTree μ S) :
    ∃ c₁ : ℝ, 0 < c₁ ∧ ∀ j (i : Fin (T.n j)),
      IsProbabilityMeasure (T.condMeasure j i) ∧
      let rj := (16 : ℝ)⁻¹ ^ j * Metric.diam S
      let m := ∫ x : ℝ, x ∂(T.condMeasure j i)
      c₁ * rj ^ 2 ≤ (∫ x : ℝ, (x - m) ^ 2 ∂(T.condMeasure j i)) ∧
      (∫ x : ℝ, (x - m) ^ 2 ∂(T.condMeasure j i)) ≤ 4 * rj ^ 2 := by
  haveI := h.prob
  obtain ⟨C_d, hCd⟩ := h.doubling
  obtain ⟨ε, hε_pos, hε_lt, hε_perf⟩ := h.uniformly_perfect
  obtain ⟨k, hk⟩ := exists_nat_gt (128 / ε)
  have hk_pow : 128 / ε ≤ (2 : ℝ) ^ k := le_trans (le_of_lt hk) (nat_le_two_pow k).2
  let c₁ : ℝ := min ((ε / 32) ^ 2 * (C_d ^ k)⁻¹) (1 / (Metric.diam S) ^ 2)
  have hc₁_pos : 0 < c₁ := by
    refine lt_min ?_ ?_
    · have := hCd.1; positivity
    · have := h.diam_pos; positivity
  refine ⟨c₁, hc₁_pos, fun j i => ?_⟩
  have hprob : IsProbabilityMeasure (T.condMeasure j i) := condMeasure_isProb h T j i
  haveI : IsProbabilityMeasure (T.condMeasure j i) := hprob
  set rj := (16 : ℝ)⁻¹ ^ j * Metric.diam S with hrj_def
  set ν := T.condMeasure j i with hν_def
  set m := ∫ x : ℝ, x ∂ν with hm_def
  have hrj_pos : 0 < rj := mul_pos (pow_pos (by norm_num) j) h.diam_pos
  have hae_ball : ∀ᵐ x ∂ν, |x - T.center j i| ≤ 2 * rj := by
    filter_upwards [condMeasure_ae_mem_cell T j i] with x hx
    have hcb := T.cell_outer j i hx
    rwa [Metric.mem_closedBall, Real.dist_eq] at hcb
  have hae_abs : ∀ᵐ x ∂ν, |x| ≤ |T.center j i| + 2 * rj := by
    filter_upwards [hae_ball] with x hx
    have htri : |x| ≤ |x - T.center j i| + |T.center j i| := by
      have := abs_add_le (x - T.center j i) (T.center j i)
      simpa [sub_add_cancel] using this
    linarith
  obtain ⟨h1, h2⟩ := integrable_of_ae_abs_le' hae_abs
  have hupper : (∫ x : ℝ, (x - m) ^ 2 ∂ν) ≤ 4 * rj ^ 2 := by
    have hshift := integral_sq_sub_shift h1 h2 (T.center j i)
    have hle_c : (∫ x : ℝ, (x - m) ^ 2 ∂ν) ≤ ∫ x : ℝ, (x - T.center j i) ^ 2 ∂ν := by
      have : 0 ≤ (m - T.center j i) ^ 2 := sq_nonneg _
      linarith
    have hc_le : (∫ x : ℝ, (x - T.center j i) ^ 2 ∂ν) ≤ 4 * rj ^ 2 := by
      have hmono : (∫ x : ℝ, (x - T.center j i) ^ 2 ∂ν) ≤ ∫ _ : ℝ, (4 * rj ^ 2) ∂ν := by
        refine integral_mono_ae (integrable_sub_sq' h1 h2 (T.center j i)) (integrable_const _) ?_
        filter_upwards [hae_ball] with x hx
        have hsq : (x - T.center j i) ^ 2 = |x - T.center j i| ^ 2 := (sq_abs _).symm
        rw [hsq]
        nlinarith [abs_nonneg (x - T.center j i)]
      simpa [integral_const, measureReal_def, measure_univ] using hmono
    exact hle_c.trans hc_le
  have hlower : c₁ * rj ^ 2 ≤ ∫ x : ℝ, (x - m) ^ 2 ∂ν := by
    cases j with
    | zero =>
      have hνμ : ν = μ := condMeasure_zero_eq h T i
      have hm0 : m = 0 := by rw [hm_def, hνμ, h.mean_zero]
      have hvar1 : (∫ x : ℝ, (x - m) ^ 2 ∂ν) = 1 := by
        rw [hm0, hνμ]
        simpa using h.var_one
      rw [hvar1]
      have hr0 : rj = Metric.diam S := by simp [hrj_def]
      have hc1_le : c₁ ≤ 1 / (Metric.diam S) ^ 2 := min_le_right _ _
      rw [hr0]
      have hdpos : 0 < (Metric.diam S) ^ 2 := sq_pos_of_pos h.diam_pos
      calc c₁ * (Metric.diam S) ^ 2
          ≤ (1 / (Metric.diam S) ^ 2) * (Metric.diam S) ^ 2 := by gcongr
        _ = 1 := div_mul_cancel₀ 1 (ne_of_gt hdpos)
    | succ j' =>
      set x := T.center (j' + 1) i
      have hxS : x ∈ S := T.center_mem (j' + 1) i
      have hr8_pos : 0 < rj / 8 := by linarith
      have hr8_lt : rj / 8 < Metric.diam S := by
        have hle1 : (16 : ℝ)⁻¹ ^ j' ≤ 1 := inv_sixteen_pow_le_one j'
        have hpow : rj = (16 : ℝ)⁻¹ ^ j' * (16 : ℝ)⁻¹ * Metric.diam S := by
          rw [hrj_def, pow_succ]
        have hd := h.diam_pos
        nlinarith
      obtain ⟨y, hy_diff, hyS⟩ := hε_perf x hxS (rj / 8) hr8_pos hr8_lt
      have hy_lt : dist y x < rj / 8 := Metric.mem_ball.mp hy_diff.1
      have hy_ge : ε * (rj / 8) ≤ dist y x := by
        by_contra hlt
        push_neg at hlt
        exact hy_diff.2 (Metric.mem_ball.mpr hlt)
      set ρ := ε * rj / 32 with hρ_def
      have hρ_pos : 0 < ρ := by positivity
      have h4r_le : 4 * rj ≤ (2 : ℝ) ^ k * ρ := by
        have h1 : 4 * rj = (128 / ε) * ρ := by rw [hρ_def]; field_simp; ring
        rw [h1]
        exact mul_le_mul_of_nonneg_right hk_pow (le_of_lt hρ_pos)
      have hmass_ball : ∀ z₀ : ℝ, z₀ ∈ S → dist z₀ x < rj / 8 →
          ENNReal.ofReal ((C_d ^ k)⁻¹) ≤ ν (Metric.ball z₀ ρ) := by
        intro z₀ hz₀ hz₀x
        have hcell_sub_ball : T.cell (j' + 1) i ⊆ Metric.ball z₀ ((2 : ℝ) ^ k * ρ) := by
          intro z hz
          rw [Metric.mem_ball]
          have hzx : dist z x ≤ 2 * rj := Metric.mem_closedBall.mp (T.cell_outer (j' + 1) i hz)
          have htri := dist_triangle z x z₀
          rw [dist_comm x z₀] at htri
          linarith
        have hball_sub_inner : Metric.ball z₀ ρ ⊆ Metric.ball x (rj / 4) := by
          intro z hz
          rw [Metric.mem_ball] at hz ⊢
          have htri := dist_triangle z z₀ x
          nlinarith
        have hball_le_inter : μ (Metric.ball z₀ ρ) ≤ μ (Metric.ball z₀ ρ ∩ T.cell (j' + 1) i) := by
          have hsub : S ∩ Metric.ball z₀ ρ ⊆ Metric.ball z₀ ρ ∩ T.cell (j' + 1) i :=
            fun z hz => ⟨hz.2, T.cell_inner (j' + 1) i (Nat.succ_le_succ (Nat.zero_le j'))
              ⟨hz.1, hball_sub_inner hz.2⟩⟩
          have hcov : Metric.ball z₀ ρ ⊆ (S ∩ Metric.ball z₀ ρ) ∪ Sᶜ := fun z hz => by
            by_cases hzS : z ∈ S
            · exact Or.inl ⟨hzS, hz⟩
            · exact Or.inr hzS
          calc μ (Metric.ball z₀ ρ)
              ≤ μ ((S ∩ Metric.ball z₀ ρ) ∪ Sᶜ) := measure_mono hcov
            _ ≤ μ (S ∩ Metric.ball z₀ ρ) + μ Sᶜ := measure_union_le _ _
            _ = μ (S ∩ Metric.ball z₀ ρ) := by rw [h.ae_mem, add_zero]
            _ ≤ μ (Metric.ball z₀ ρ ∩ T.cell (j' + 1) i) := measure_mono hsub
        have ha0 : μ (T.cell (j' + 1) i) ≠ 0 := ne_of_gt (T.cell_pos (j' + 1) i)
        have haT : μ (T.cell (j' + 1) i) ≠ ⊤ := measure_ne_top μ _
        have hDpos : 0 < C_d ^ k := pow_pos hCd.1 k
        have hD0 : ENNReal.ofReal (C_d ^ k) ≠ 0 := ne_of_gt (ENNReal.ofReal_pos.mpr hDpos)
        have hDT : ENNReal.ofReal (C_d ^ k) ≠ ⊤ := ENNReal.ofReal_ne_top
        have hmul : μ (T.cell (j' + 1) i) ≤ ENNReal.ofReal (C_d ^ k) * μ (Metric.ball z₀ ρ) := by
          rw [ENNReal.ofReal_pow (le_of_lt hCd.1)]
          exact (measure_mono hcell_sub_ball).trans (doubling_iter' hCd hz₀ hρ_pos k)
        have hstep1 : (ENNReal.ofReal (C_d ^ k))⁻¹ * μ (T.cell (j' + 1) i) ≤
            μ (Metric.ball z₀ ρ) := by
          calc (ENNReal.ofReal (C_d ^ k))⁻¹ * μ (T.cell (j' + 1) i)
              ≤ (ENNReal.ofReal (C_d ^ k))⁻¹ *
                  (ENNReal.ofReal (C_d ^ k) * μ (Metric.ball z₀ ρ)) := by gcongr
            _ = ((ENNReal.ofReal (C_d ^ k))⁻¹ * ENNReal.ofReal (C_d ^ k)) *
                  μ (Metric.ball z₀ ρ) := by rw [mul_assoc]
            _ = μ (Metric.ball z₀ ρ) := by rw [ENNReal.inv_mul_cancel hD0 hDT, one_mul]
        have hstep2 : ENNReal.ofReal ((C_d ^ k)⁻¹) ≤
            (μ (T.cell (j' + 1) i))⁻¹ * μ (Metric.ball z₀ ρ) := by
          rw [ENNReal.ofReal_inv_of_pos hDpos]
          calc (ENNReal.ofReal (C_d ^ k))⁻¹
              = (μ (T.cell (j' + 1) i))⁻¹ *
                  ((ENNReal.ofReal (C_d ^ k))⁻¹ * μ (T.cell (j' + 1) i)) := by
                rw [mul_comm (ENNReal.ofReal (C_d ^ k))⁻¹, ← mul_assoc,
                  ENNReal.inv_mul_cancel ha0 haT, one_mul]
            _ ≤ (μ (T.cell (j' + 1) i))⁻¹ * μ (Metric.ball z₀ ρ) := by gcongr
        have hνB : ν (Metric.ball z₀ ρ) =
            (μ (T.cell (j' + 1) i))⁻¹ * μ (Metric.ball z₀ ρ ∩ T.cell (j' + 1) i) := by
          rw [hν_def, NestedCellTree.condMeasure, Measure.smul_apply, smul_eq_mul,
            Measure.restrict_apply Metric.isOpen_ball.measurableSet]
        rw [hνB]
        exact hstep2.trans (by gcongr)
      have hex_z₀ : ∃ z₀ : ℝ, z₀ ∈ S ∧ dist z₀ x < rj / 8 ∧ ε * rj / 16 ≤ |z₀ - m| := by
        have htri : dist y x ≤ |y - m| + |x - m| := by
          have := dist_triangle y m x
          rwa [Real.dist_eq, Real.dist_eq, Real.dist_eq, abs_sub_comm m x] at this
        by_cases hxm : ε * rj / 16 ≤ |x - m|
        · exact ⟨x, hxS, by rw [dist_self]; exact hr8_pos, hxm⟩
        · refine ⟨y, hyS, hy_lt, ?_⟩
          linarith
      obtain ⟨z₀, hz₀S, hz₀x, hz₀m⟩ := hex_z₀
      have hν_ge : ENNReal.ofReal ((C_d ^ k)⁻¹) ≤ ν (Metric.ball z₀ ρ) :=
        hmass_ball z₀ hz₀S hz₀x
      have hν_real_ge : (C_d ^ k)⁻¹ ≤ (ν (Metric.ball z₀ ρ)).toReal := by
        have h1 := ENNReal.toReal_mono (measure_ne_top ν _) hν_ge
        rwa [ENNReal.toReal_ofReal (by have := hCd.1; positivity)] at h1
      let g : ℝ → ℝ := (Metric.ball z₀ ρ).indicator (fun _ => ρ ^ 2)
      have hg_meas : Measurable g := measurable_const.indicator Metric.isOpen_ball.measurableSet
      have hg_int : Integrable g ν := by
        refine (integrable_const (ρ ^ 2)).mono' hg_meas.aestronglyMeasurable
          (Filter.Eventually.of_forall fun z => ?_)
        by_cases hz : z ∈ Metric.ball z₀ ρ
        · simp [g, hz, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ρ)]
        · simp [g, hz, sq_nonneg ρ]
      have hg_le : ∀ z : ℝ, g z ≤ (z - m) ^ 2 := by
        intro z
        by_cases hz : z ∈ Metric.ball z₀ ρ
        · simp only [g, Set.indicator_of_mem hz]
          have hzz₀ : |z - z₀| < ρ := by rwa [Metric.mem_ball, Real.dist_eq] at hz
          have htri : |z₀ - m| ≤ |z - z₀| + |z - m| := by
            have := abs_add_le (z₀ - z) (z - m)
            rw [abs_sub_comm z₀ z] at this
            simpa [sub_add_sub_cancel] using this
          have hzm : ρ ≤ |z - m| := by rw [hρ_def] at hzz₀ ⊢; linarith
          have hsq : (z - m) ^ 2 = |z - m| ^ 2 := (sq_abs _).symm
          rw [hsq]
          nlinarith
        · simp only [g, Set.indicator_of_notMem hz]
          exact sq_nonneg _
      have hint_g : (∫ z : ℝ, g z ∂ν) = (ν (Metric.ball z₀ ρ)).toReal * ρ ^ 2 := by
        simp [g, integral_indicator_const, Metric.isOpen_ball.measurableSet,
          measureReal_def, smul_eq_mul]
      have hmono := integral_mono_ae hg_int (integrable_sub_sq' h1 h2 m)
        (Filter.Eventually.of_forall hg_le)
      rw [hint_g] at hmono
      have hc1_le : c₁ ≤ (ε / 32) ^ 2 * (C_d ^ k)⁻¹ := min_le_left _ _
      calc c₁ * rj ^ 2
          ≤ ((ε / 32) ^ 2 * (C_d ^ k)⁻¹) * rj ^ 2 := by gcongr
        _ = (C_d ^ k)⁻¹ * ρ ^ 2 := by rw [hρ_def]; ring
        _ ≤ (ν (Metric.ball z₀ ρ)).toReal * ρ ^ 2 := by gcongr
        _ ≤ ∫ z : ℝ, (z - m) ^ 2 ∂ν := hmono
  exact ⟨hprob, hlower, hupper⟩

/-! ### Private helpers for Step 3 (`refine_cell_mixture_to_target`) -/

private lemma nat_le_sixteen_pow (n : ℕ) : (1 : ℝ) ≤ (16 : ℝ) ^ n ∧ (n : ℝ) ≤ (16 : ℝ) ^ n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    push_cast
    rw [pow_succ]
    exact ⟨by nlinarith, by nlinarith⟩

private lemma inv_sixteen_pow_anti {a b : ℕ} (h : a ≤ b) : (16 : ℝ)⁻¹ ^ b ≤ (16 : ℝ)⁻¹ ^ a := by
  induction h with
  | refl => exact le_rfl
  | @step m _ ih =>
    rw [pow_succ]
    have hnn : (0 : ℝ) ≤ (16 : ℝ)⁻¹ ^ m := by positivity
    nlinarith

private lemma integrable_finset_sum_smul_measure {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (a : ι → ℝ) (ν : ι → Measure ℝ) {f : ℝ → ℝ}
    (hf : ∀ i ∈ s, Integrable f (ν i)) :
    Integrable f (∑ i ∈ s, ENNReal.ofReal (a i) • ν i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact ((hf i (Finset.mem_insert_self i s)).smul_measure ENNReal.ofReal_ne_top).add_measure
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

private lemma integral_finset_sum_smul_measure' {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (a : ι → ℝ) (ha : ∀ i ∈ s, 0 ≤ a i) (ν : ι → Measure ℝ) {f : ℝ → ℝ}
    (hf : ∀ i ∈ s, Integrable f (ν i)) :
    (∫ x, f x ∂(∑ i ∈ s, ENNReal.ofReal (a i) • ν i)) =
      ∑ i ∈ s, a i * ∫ x, f x ∂(ν i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    have hi_int : Integrable f (ENNReal.ofReal (a i) • ν i) :=
      (hf i (Finset.mem_insert_self i s)).smul_measure ENNReal.ofReal_ne_top
    have hs_int : Integrable f (∑ j ∈ s, ENNReal.ofReal (a j) • ν j) :=
      integrable_finset_sum_smul_measure s a ν fun j hj => hf j (Finset.mem_insert_of_mem hj)
    rw [integral_add_measure hi_int hs_int, integral_smul_measure, smul_eq_mul,
      ENNReal.toReal_ofReal (ha i (Finset.mem_insert_self i s)),
      ih (fun j hj => ha j (Finset.mem_insert_of_mem hj))
        (fun j hj => hf j (Finset.mem_insert_of_mem hj))]

private lemma cellChildMixture_isProb {μ : Measure ℝ} {S : Set ℝ}
    {T : NestedCellTree μ S} (hprob : ∀ j i, IsProbabilityMeasure (T.condMeasure j i))
    (M : CellChildMixture T) : IsProbabilityMeasure M.toMeasure := by
  refine ⟨?_⟩
  rw [CellChildMixture.toMeasure, Measure.finset_sum_apply]
  have h1 : ∀ c : Fin (T.n (M.level + 1)),
      (ENNReal.ofReal (M.weights c) • T.condMeasure (M.level + 1) c) Set.univ =
        ENNReal.ofReal (M.weights c) := by
    intro c
    haveI := hprob (M.level + 1) c
    rw [Measure.smul_apply, smul_eq_mul, measure_univ, mul_one]
  simp_rw [h1]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun c _ => M.weights_nonneg c), M.weights_sum,
    ENNReal.ofReal_one]

private lemma cellChildMixture_ae_ball {μ : Measure ℝ} {S : Set ℝ}
    {T : NestedCellTree μ S} (M : CellChildMixture T) :
    ∀ᵐ x ∂M.toMeasure,
      |x - T.center M.level M.parentCell| ≤ 2 * ((16 : ℝ)⁻¹ ^ M.level * Metric.diam S) := by
  let B := Metric.closedBall (T.center M.level M.parentCell)
    (2 * ((16 : ℝ)⁻¹ ^ M.level * Metric.diam S))
  have haeB : ∀ᵐ x ∂M.toMeasure, x ∈ B := by
    rw [ae_iff]
    change M.toMeasure Bᶜ = 0
    rw [CellChildMixture.toMeasure, Measure.finset_sum_apply]
    refine Finset.sum_eq_zero fun c _ => ?_
    rw [Measure.smul_apply, smul_eq_mul]
    by_cases hpar : T.par M.level c = M.parentCell
    · have hsub : T.cell (M.level + 1) c ⊆ B := by
        intro x hx
        have hmem_p : x ∈ T.cell M.level M.parentCell := by
          rw [← T.cell_union M.level M.parentCell]
          exact Set.mem_iUnion₂.mpr ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ c, hpar⟩, hx⟩
        exact T.cell_outer M.level M.parentCell hmem_p
      have hzero : (T.condMeasure (M.level + 1) c) Bᶜ = 0 := by
        rw [NestedCellTree.condMeasure, Measure.smul_apply, smul_eq_mul,
          Measure.restrict_apply Metric.isClosed_closedBall.measurableSet.compl]
        have hempty : Bᶜ ∩ T.cell (M.level + 1) c = ∅ := by
          ext x
          simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_empty_iff_false, iff_false,
            not_and]
          intro hnot hx
          exact hnot (hsub hx)
        rw [hempty, measure_empty, mul_zero]
      rw [hzero, mul_zero]
    · rw [M.weights_supp c hpar, ENNReal.ofReal_zero, zero_mul]
  filter_upwards [haeB] with x hx
  rwa [Metric.mem_closedBall, Real.dist_eq] at hx

private lemma cellChildMixture_integrable {μ : Measure ℝ} {S : Set ℝ}
    {T : NestedCellTree μ S} (hprob : ∀ j i, IsProbabilityMeasure (T.condMeasure j i))
    (M : CellChildMixture T) :
    Integrable (fun x : ℝ => x) M.toMeasure ∧ Integrable (fun x : ℝ => x ^ 2) M.toMeasure := by
  haveI := cellChildMixture_isProb hprob M
  refine integrable_of_ae_abs_le' (R := |T.center M.level M.parentCell| +
    2 * ((16 : ℝ)⁻¹ ^ M.level * Metric.diam S)) ?_
  filter_upwards [cellChildMixture_ae_ball M] with x hx
  have htri : |x| ≤ |x - T.center M.level M.parentCell| + |T.center M.level M.parentCell| := by
    have := abs_add_le (x - T.center M.level M.parentCell) (T.center M.level M.parentCell)
    simpa [sub_add_cancel] using this
  linarith

private lemma cellChildMixture_ae_residual {μ : Measure ℝ} {S : Set ℝ}
    {T : NestedCellTree μ S} (hprob : ∀ j i, IsProbabilityMeasure (T.condMeasure j i))
    (M : CellChildMixture T) :
    ∀ᵐ x ∂M.toMeasure,
      |x - ∫ y : ℝ, y ∂M.toMeasure| ≤ 4 * ((16 : ℝ)⁻¹ ^ M.level * Metric.diam S) := by
  haveI := cellChildMixture_isProb hprob M
  obtain ⟨h1, _⟩ := cellChildMixture_integrable hprob M
  set c := T.center M.level M.parentCell
  set rj := (16 : ℝ)⁻¹ ^ M.level * Metric.diam S
  set u := ∫ y : ℝ, y ∂M.toMeasure
  have huc : |u - c| ≤ 2 * rj := by
    have heq : u - c = ∫ x : ℝ, (x - c) ∂M.toMeasure := by
      rw [integral_sub h1 (integrable_const c), integral_const]
      simp [measureReal_def, measure_univ, u]
    rw [heq]
    have h1' : |∫ x : ℝ, (x - c) ∂M.toMeasure| ≤ ∫ x : ℝ, |x - c| ∂M.toMeasure := by
      simpa only [Real.norm_eq_abs] using
        norm_integral_le_integral_norm (fun x : ℝ => x - c)
    have hint_abs : Integrable (fun x : ℝ => |x - c|) M.toMeasure :=
      (h1.sub (integrable_const c)).norm
    have h2' : (∫ x : ℝ, |x - c| ∂M.toMeasure) ≤ ∫ _ : ℝ, (2 * rj) ∂M.toMeasure :=
      integral_mono_ae hint_abs (integrable_const _) (cellChildMixture_ae_ball M)
    have h3' : (∫ _ : ℝ, (2 * rj) ∂M.toMeasure) = 2 * rj := by
      simp [integral_const, measureReal_def, measure_univ]
    linarith
  filter_upwards [cellChildMixture_ae_ball M] with x hx
  change |x - c| ≤ 2 * rj at hx
  have htri : |x - u| ≤ |x - c| + |u - c| := by
    have := abs_add_le (x - c) (c - u)
    rw [abs_sub_comm c u] at this
    simpa [sub_add_sub_cancel] using this
  linarith

private lemma cellChildMixture_var_upper {μ : Measure ℝ} {S : Set ℝ}
    {T : NestedCellTree μ S} (hprob : ∀ j i, IsProbabilityMeasure (T.condMeasure j i))
    (M : CellChildMixture T) :
    (∫ x : ℝ, (x - ∫ y : ℝ, y ∂M.toMeasure) ^ 2 ∂M.toMeasure) ≤
      4 * ((16 : ℝ)⁻¹ ^ M.level * Metric.diam S) ^ 2 := by
  haveI := cellChildMixture_isProb hprob M
  obtain ⟨h1, h2⟩ := cellChildMixture_integrable hprob M
  set c := T.center M.level M.parentCell
  set rj := (16 : ℝ)⁻¹ ^ M.level * Metric.diam S
  set u := ∫ y : ℝ, y ∂M.toMeasure
  have hshift := integral_sq_sub_shift h1 h2 c
  have hle_c : (∫ x : ℝ, (x - u) ^ 2 ∂M.toMeasure) ≤ ∫ x : ℝ, (x - c) ^ 2 ∂M.toMeasure := by
    have : 0 ≤ (u - c) ^ 2 := sq_nonneg _
    linarith
  have hc_le : (∫ x : ℝ, (x - c) ^ 2 ∂M.toMeasure) ≤ 4 * rj ^ 2 := by
    have hmono : (∫ x : ℝ, (x - c) ^ 2 ∂M.toMeasure) ≤ ∫ _ : ℝ, (4 * rj ^ 2) ∂M.toMeasure := by
      refine integral_mono_ae (integrable_sub_sq' h1 h2 c) (integrable_const _) ?_
      filter_upwards [cellChildMixture_ae_ball M] with x hx
      change |x - c| ≤ 2 * rj at hx
      have hsq : (x - c) ^ 2 = |x - c| ^ 2 := (sq_abs _).symm
      rw [hsq]
      nlinarith [abs_nonneg (x - c)]
    simpa [integral_const, measureReal_def, measure_univ] using hmono
  exact hle_c.trans hc_le

private lemma condMeasure_integrable {μ : Measure ℝ} {S : Set ℝ}
    {T : NestedCellTree μ S} (hprob : ∀ j i, IsProbabilityMeasure (T.condMeasure j i))
    (j : ℕ) (i : Fin (T.n j)) :
    Integrable (fun x : ℝ => x) (T.condMeasure j i) ∧
    Integrable (fun x : ℝ => x ^ 2) (T.condMeasure j i) := by
  haveI := hprob j i
  refine integrable_of_ae_abs_le' (R := |T.center j i| +
    2 * ((16 : ℝ)⁻¹ ^ j * Metric.diam S)) ?_
  filter_upwards [condMeasure_ae_mem_cell T j i] with x hx
  have hcb : |x - T.center j i| ≤ 2 * ((16 : ℝ)⁻¹ ^ j * Metric.diam S) := by
    have := T.cell_outer j i hx
    rwa [Metric.mem_closedBall, Real.dist_eq] at this
  have htri : |x| ≤ |x - T.center j i| + |T.center j i| := by
    have := abs_add_le (x - T.center j i) (T.center j i)
    simpa [sub_add_cancel] using this
  linarith

private lemma cellChildMixture_mean_and_var {μ : Measure ℝ} {S : Set ℝ}
    {T : NestedCellTree μ S} (hprob : ∀ j i, IsProbabilityMeasure (T.condMeasure j i))
    (M : CellChildMixture T) :
    let m_c : Fin (T.n (M.level + 1)) → ℝ := fun c => ∫ x : ℝ, x ∂(T.condMeasure (M.level + 1) c)
    let v_c : Fin (T.n (M.level + 1)) → ℝ :=
      fun c => ∫ x : ℝ, (x - m_c c) ^ 2 ∂(T.condMeasure (M.level + 1) c)
    (∫ x : ℝ, x ∂M.toMeasure) = ∑ c, M.weights c * m_c c ∧
    (∫ x : ℝ, (x - ∫ y : ℝ, y ∂M.toMeasure) ^ 2 ∂M.toMeasure) =
      ∑ c, M.weights c * (v_c c + (m_c c - ∑ d, M.weights d * m_c d) ^ 2) := by
  intro m_c v_c
  have hmean : (∫ x : ℝ, x ∂M.toMeasure) = ∑ c, M.weights c * m_c c := by
    rw [CellChildMixture.toMeasure]
    exact integral_finset_sum_smul_measure' Finset.univ M.weights
      (fun c _ => M.weights_nonneg c) (fun c => T.condMeasure (M.level + 1) c)
      (fun c _ => (condMeasure_integrable hprob (M.level + 1) c).1)
  refine ⟨hmean, ?_⟩
  rw [hmean]
  set u := ∑ d, M.weights d * m_c d
  rw [CellChildMixture.toMeasure]
  rw [integral_finset_sum_smul_measure' Finset.univ M.weights
    (fun c _ => M.weights_nonneg c) (fun c => T.condMeasure (M.level + 1) c)
    (fun c _ => by
      haveI := hprob (M.level + 1) c
      have ⟨h1, h2⟩ := condMeasure_integrable hprob (M.level + 1) c
      exact integrable_sub_sq' h1 h2 u)]
  refine Finset.sum_congr rfl fun c _ => ?_
  haveI := hprob (M.level + 1) c
  have ⟨h1, h2⟩ := condMeasure_integrable hprob (M.level + 1) c
  rw [integral_sq_sub_shift h1 h2 u]

private lemma cellChildMixture_var_lower {μ : Measure ℝ} {S : Set ℝ}
    {T : NestedCellTree μ S} {c₁ : ℝ}
    (hvar : ∀ j (i : Fin (T.n j)),
      IsProbabilityMeasure (T.condMeasure j i) ∧
      let rj := (16 : ℝ)⁻¹ ^ j * Metric.diam S
      let m := ∫ x : ℝ, x ∂(T.condMeasure j i)
      c₁ * rj ^ 2 ≤ (∫ x : ℝ, (x - m) ^ 2 ∂(T.condMeasure j i)) ∧
      (∫ x : ℝ, (x - m) ^ 2 ∂(T.condMeasure j i)) ≤ 4 * rj ^ 2)
    (M : CellChildMixture T) :
    c₁ * ((16 : ℝ)⁻¹ ^ (M.level + 1) * Metric.diam S) ^ 2 ≤
      ∫ x : ℝ, (x - ∫ y : ℝ, y ∂M.toMeasure) ^ 2 ∂M.toMeasure := by
  have hprob : ∀ j i, IsProbabilityMeasure (T.condMeasure j i) := fun j i => (hvar j i).1
  rw [(cellChildMixture_mean_and_var hprob M).2]
  set r1 := (16 : ℝ)⁻¹ ^ (M.level + 1) * Metric.diam S
  calc c₁ * r1 ^ 2
      = (∑ c : Fin (T.n (M.level + 1)), M.weights c) * (c₁ * r1 ^ 2) := by
          rw [M.weights_sum, one_mul]
    _ = ∑ c : Fin (T.n (M.level + 1)), M.weights c * (c₁ * r1 ^ 2) := by
          rw [Finset.sum_mul]
    _ ≤ ∑ c : Fin (T.n (M.level + 1)),
          M.weights c * ((∫ x : ℝ, (x - ∫ y, y ∂(T.condMeasure (M.level + 1) c)) ^ 2
            ∂(T.condMeasure (M.level + 1) c)) +
            ((∫ x : ℝ, x ∂(T.condMeasure (M.level + 1) c)) -
              ∑ d, M.weights d * ∫ x : ℝ, x ∂(T.condMeasure (M.level + 1) d)) ^ 2) := by
          refine Finset.sum_le_sum fun c _ => ?_
          have hvc := (hvar (M.level + 1) c).2.1
          have hsq : 0 ≤ ((∫ x : ℝ, x ∂(T.condMeasure (M.level + 1) c)) -
              ∑ d, M.weights d * ∫ x : ℝ, x ∂(T.condMeasure (M.level + 1) d)) ^ 2 := sq_nonneg _
          exact mul_le_mul_of_nonneg_left (le_add_of_le_of_nonneg hvc hsq) (M.weights_nonneg c)

private lemma cellChildMixture_ae_residual_of_var_eq {μ : Measure ℝ} {S : Set ℝ}
    {T : NestedCellTree μ S} {c₁ : ℝ} (hc₁ : 0 < c₁)
    (hvar : ∀ j (i : Fin (T.n j)),
      IsProbabilityMeasure (T.condMeasure j i) ∧
      let rj := (16 : ℝ)⁻¹ ^ j * Metric.diam S
      let m := ∫ x : ℝ, x ∂(T.condMeasure j i)
      c₁ * rj ^ 2 ≤ (∫ x : ℝ, (x - m) ^ 2 ∂(T.condMeasure j i)) ∧
      (∫ x : ℝ, (x - m) ^ 2 ∂(T.condMeasure j i)) ≤ 4 * rj ^ 2)
    (M : CellChildMixture T) {v' : ℝ} (hv'_pos : 0 < v')
    (hM_eq : (∫ x : ℝ, (x - ∫ y : ℝ, y ∂M.toMeasure) ^ 2 ∂M.toMeasure) = v') :
    ∀ᵐ x ∂M.toMeasure,
      |x - ∫ y : ℝ, y ∂M.toMeasure| ≤ (64 / Real.sqrt c₁) * Real.sqrt v' := by
  have hprob : ∀ j i, IsProbabilityMeasure (T.condMeasure j i) := fun j i => (hvar j i).1
  have hlow := cellChildMixture_var_lower hvar M
  rw [hM_eq] at hlow
  set rj := (16 : ℝ)⁻¹ ^ M.level * Metric.diam S
  set B := (64 / Real.sqrt c₁) * Real.sqrt v'
  have hrj_nn : 0 ≤ rj := by
    have : 0 ≤ Metric.diam S := Metric.diam_nonneg
    positivity
  have hB_nn : 0 ≤ B := by positivity
  have hB_sq : B ^ 2 = (4096 / c₁) * v' := by
    rw [show B = (64 / Real.sqrt c₁) * Real.sqrt v' from rfl, mul_pow, div_pow,
      Real.sq_sqrt (le_of_lt hc₁), Real.sq_sqrt (le_of_lt hv'_pos)]
    norm_num
  have hlow' : (4 * rj) ^ 2 ≤ B ^ 2 := by
    rw [hB_sq]
    have hpow : (16 : ℝ)⁻¹ ^ (M.level + 1) * Metric.diam S = rj / 16 := by
      rw [pow_succ]; ring
    rw [hpow] at hlow
    have h4eq : (4 * rj) ^ 2 = (4096 / c₁) * (c₁ * (rj / 16) ^ 2) := by
      field_simp; ring
    rw [h4eq]
    exact mul_le_mul_of_nonneg_left hlow (by positivity)
  have h4r_le : 4 * rj ≤ B := by nlinarith
  filter_upwards [cellChildMixture_ae_residual hprob M] with x hx
  exact hx.trans h4r_le

private noncomputable def expandCell {μ : Measure ℝ} {S : Set ℝ}
    (T : NestedCellTree μ S) (h : FractalDisorderLaw μ S)
    (j : ℕ) (p : Fin (T.n j)) : CellChildMixture T where
  level := j
  parentCell := p
  weights := fun c =>
    if T.par j c = p then (μ (T.cell (j + 1) c) / μ (T.cell j p)).toReal else 0
  weights_nonneg := fun c => by
    split_ifs
    · exact ENNReal.toReal_nonneg
    · exact le_rfl
  weights_supp := fun c hc => if_neg hc
  weights_sum := by
    haveI := h.prob
    let D := Finset.univ.filter (fun c : Fin (T.n (j + 1)) => T.par j c = p)
    have hdisj : Set.PairwiseDisjoint (D : Set (Fin (T.n (j + 1)))) (fun c => T.cell (j + 1) c) := by
      intro c₁ hc₁ c₂ hc₂ hne
      exact T.cell_disj j p c₁ c₂ (Finset.mem_filter.mp hc₁).2 (Finset.mem_filter.mp hc₂).2 hne
    have hsum_meas : (∑ c ∈ D, μ (T.cell (j + 1) c)) = μ (T.cell j p) := by
      rw [← measure_biUnion_finset hdisj (fun c _ => T.cell_meas (j + 1) c), T.cell_union j p]
    have hne0 : μ (T.cell j p) ≠ 0 := ne_of_gt (T.cell_pos j p)
    have hneT : μ (T.cell j p) ≠ ⊤ := measure_ne_top μ _
    calc (∑ c : Fin (T.n (j + 1)),
            if T.par j c = p then (μ (T.cell (j + 1) c) / μ (T.cell j p)).toReal else 0)
        = ∑ c ∈ D, (μ (T.cell (j + 1) c) / μ (T.cell j p)).toReal := by
            rw [← Finset.sum_filter]
      _ = (∑ c ∈ D, μ (T.cell (j + 1) c) / μ (T.cell j p)).toReal := by
            rw [ENNReal.toReal_sum]
            intro c _
            exact ENNReal.div_ne_top (measure_ne_top μ _) hne0
      _ = ((∑ c ∈ D, μ (T.cell (j + 1) c)) / μ (T.cell j p)).toReal := by
            simp_rw [div_eq_mul_inv]
            rw [Finset.sum_mul]
      _ = (μ (T.cell j p) / μ (T.cell j p)).toReal := by rw [hsum_meas]
      _ = 1 := by rw [ENNReal.div_self hne0 hneT, ENNReal.toReal_one]

private lemma expandCell_toMeasure {μ : Measure ℝ} {S : Set ℝ}
    (T : NestedCellTree μ S) (h : FractalDisorderLaw μ S)
    (j : ℕ) (p : Fin (T.n j)) :
    (expandCell T h j p).toMeasure = T.condMeasure j p := by
  haveI := h.prob
  let D := Finset.univ.filter (fun c : Fin (T.n (j + 1)) => T.par j c = p)
  have hne0 : μ (T.cell j p) ≠ 0 := ne_of_gt (T.cell_pos j p)
  ext A hA
  rw [CellChildMixture.toMeasure, Measure.finset_sum_apply]
  have hstep : ∀ c : Fin (T.n (j + 1)),
      (ENNReal.ofReal ((expandCell T h j p).weights c) • T.condMeasure (j + 1) c) A =
        if T.par j c = p then
          (μ (T.cell j p))⁻¹ * μ (A ∩ T.cell (j + 1) c)
        else 0 := by
    intro c
    rw [Measure.smul_apply, smul_eq_mul]
    simp only [expandCell]
    by_cases hc : T.par j c = p
    · rw [if_pos hc, if_pos hc,
        ENNReal.ofReal_toReal (ENNReal.div_ne_top (measure_ne_top μ _) hne0),
        NestedCellTree.condMeasure, Measure.smul_apply, smul_eq_mul,
        Measure.restrict_apply hA,
        div_eq_mul_inv, mul_comm (μ (T.cell (j + 1) c)), mul_assoc,
        ← mul_assoc (μ (T.cell (j + 1) c)),
        ENNReal.mul_inv_cancel (ne_of_gt (T.cell_pos (j + 1) c)) (measure_ne_top μ _),
        one_mul]
    · rw [if_neg hc, if_neg hc, ENNReal.ofReal_zero, zero_mul]
  change (∑ c : Fin (T.n (j + 1)),
      (ENNReal.ofReal ((expandCell T h j p).weights c) • T.condMeasure (j + 1) c) A) =
    (T.condMeasure j p) A
  simp_rw [hstep]
  rw [← Finset.sum_filter, ← Finset.mul_sum]
  have hdisj : Set.PairwiseDisjoint (D : Set (Fin (T.n (j + 1))))
      (fun c => A ∩ T.cell (j + 1) c) := by
    intro c₁ hc₁ c₂ hc₂ hne
    exact (T.cell_disj j p c₁ c₂ (Finset.mem_filter.mp hc₁).2 (Finset.mem_filter.mp hc₂).2 hne).mono
      Set.inter_subset_right Set.inter_subset_right
  have hU : (⋃ c ∈ D, A ∩ T.cell (j + 1) c) = A ∩ T.cell j p := by
    rw [← T.cell_union j p]
    ext x
    simp only [Set.mem_iUnion, Set.mem_inter_iff, exists_prop, D]
    exact ⟨fun ⟨c, hc, hxA, hxc⟩ => ⟨hxA, c, hc, hxc⟩,
           fun ⟨hxA, c, hc, hxc⟩ => ⟨c, hc, hxA, hxc⟩⟩
  have hsum_A : (∑ c ∈ D, μ (A ∩ T.cell (j + 1) c)) = μ (A ∩ T.cell j p) := by
    rw [← measure_biUnion_finset hdisj (fun c _ => hA.inter (T.cell_meas (j + 1) c)), hU]
  change (μ (T.cell j p))⁻¹ * (∑ c ∈ D, μ (A ∩ T.cell (j + 1) c)) = (T.condMeasure j p) A
  rw [hsum_A, NestedCellTree.condMeasure, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply hA]

/-- Step 3: Exact finite disintegration of any `CellChildMixture` with variance `≥ v' > 0`
into finitely many `CellChildMixture`s each having exact variance `v'` and residual
bound `|x - mean| ≤ (64 / √c₁) * √v'` a.s. -/
theorem refine_cell_mixture_to_target {μ : Measure ℝ} {S : Set ℝ}
    (h : FractalDisorderLaw μ S) (T : NestedCellTree μ S)
    {c₁ : ℝ} (hc₁ : 0 < c₁)
    (hvar : ∀ j (i : Fin (T.n j)),
      IsProbabilityMeasure (T.condMeasure j i) ∧
      let rj := (16 : ℝ)⁻¹ ^ j * Metric.diam S
      let m := ∫ x : ℝ, x ∂(T.condMeasure j i)
      c₁ * rj ^ 2 ≤ (∫ x : ℝ, (x - m) ^ 2 ∂(T.condMeasure j i)) ∧
      (∫ x : ℝ, (x - m) ^ 2 ∂(T.condMeasure j i)) ≤ 4 * rj ^ 2)
    (M : CellChildMixture T) {v' : ℝ} (hv'_pos : 0 < v')
    (hM_var : v' ≤ ∫ x : ℝ, (x - ∫ y : ℝ, y ∂M.toMeasure) ^ 2 ∂M.toMeasure) :
    ∃ (N : ℕ) (w : Fin N → ℝ) (out : Fin N → CellChildMixture T),
      (∀ a, 0 < w a) ∧
      (∑ a, w a) = 1 ∧
      (∑ a, ENNReal.ofReal (w a) • (out a).toMeasure) = M.toMeasure ∧
      (∀ a, IsProbabilityMeasure (out a).toMeasure) ∧
      (∀ a, (∫ x : ℝ, (x - ∫ y : ℝ, y ∂(out a).toMeasure) ^ 2 ∂(out a).toMeasure) = v') ∧
      (∀ a, ∀ᵐ x ∂(out a).toMeasure,
        |x - ∫ y : ℝ, y ∂(out a).toMeasure| ≤ (64 / Real.sqrt c₁) * Real.sqrt v') := by
  have hprob : ∀ j i, IsProbabilityMeasure (T.condMeasure j i) := fun j i => (hvar j i).1
  -- Find a level ceiling `j_max` with `4 * r(j_max)^2 < v'`.
  obtain ⟨j_max, hj_max⟩ := exists_nat_gt (max 1 (4 * (Metric.diam S) ^ 2 / v'))
  have hj_max_lt : 4 * ((16 : ℝ)⁻¹ ^ j_max * Metric.diam S) ^ 2 < v' := by
    have hj_gt : 4 * (Metric.diam S) ^ 2 / v' < (j_max : ℝ) :=
      lt_of_le_of_lt (le_max_right _ _) hj_max
    have hj_mul : 4 * (Metric.diam S) ^ 2 < v' * (j_max : ℝ) := by
      rwa [div_lt_iff₀ hv'_pos, mul_comm (j_max : ℝ) v'] at hj_gt
    have ⟨h1_le, hj_le⟩ := nat_le_sixteen_pow j_max
    have hj_le_sq : (j_max : ℝ) ≤ ((16 : ℝ) ^ j_max) ^ 2 := by nlinarith
    have hpow_pos : (0 : ℝ) < ((16 : ℝ) ^ j_max) ^ 2 := by positivity
    have heq : 4 * ((16 : ℝ)⁻¹ ^ j_max * Metric.diam S) ^ 2 =
        (4 * (Metric.diam S) ^ 2) / ((16 : ℝ) ^ j_max) ^ 2 := by
      rw [mul_pow, inv_pow, div_eq_mul_inv]; ring
    rw [heq, div_lt_iff₀ hpow_pos]
    nlinarith
  have hlevel_lt : ∀ (Q : CellChildMixture T),
      v' ≤ (∫ x : ℝ, (x - ∫ y : ℝ, y ∂Q.toMeasure) ^ 2 ∂Q.toMeasure) → Q.level < j_max := by
    intro Q hQ
    by_contra hge
    push_neg at hge
    have hup := cellChildMixture_var_upper hprob Q
    have hanti := inv_sixteen_pow_anti hge
    have hnn : 0 ≤ (16 : ℝ)⁻¹ ^ Q.level * Metric.diam S := by
      have := h.diam_pos; positivity
    have hle_r : (16 : ℝ)⁻¹ ^ Q.level * Metric.diam S ≤
        (16 : ℝ)⁻¹ ^ j_max * Metric.diam S :=
      mul_le_mul_of_nonneg_right hanti (le_of_lt h.diam_pos)
    have hle_sq : 4 * ((16 : ℝ)⁻¹ ^ Q.level * Metric.diam S) ^ 2 ≤
        4 * ((16 : ℝ)⁻¹ ^ j_max * Metric.diam S) ^ 2 := by nlinarith
    linarith
  let Goal : CellChildMixture T → Prop := fun Q =>
    ∃ (N : ℕ) (w : Fin N → ℝ) (out : Fin N → CellChildMixture T),
      (∀ a, 0 < w a) ∧
      (∑ a, w a) = 1 ∧
      (∑ a, ENNReal.ofReal (w a) • (out a).toMeasure) = Q.toMeasure ∧
      (∀ a, IsProbabilityMeasure (out a).toMeasure) ∧
      (∀ a, (∫ x : ℝ, (x - ∫ y : ℝ, y ∂(out a).toMeasure) ^ 2 ∂(out a).toMeasure) = v') ∧
      (∀ a, ∀ᵐ x ∂(out a).toMeasure,
        |x - ∫ y : ℝ, y ∂(out a).toMeasure| ≤ (64 / Real.sqrt c₁) * Real.sqrt v')
  have htriv : ∀ (Q : CellChildMixture T),
      (∫ x : ℝ, (x - ∫ y : ℝ, y ∂Q.toMeasure) ^ 2 ∂Q.toMeasure) = v' → Goal Q := by
    intro Q hQeq
    refine ⟨1, fun _ => 1, fun _ => Q, fun _ => zero_lt_one, by simp,
      by simp, fun _ => cellChildMixture_isProb hprob Q, fun _ => hQeq,
      fun _ => cellChildMixture_ae_residual_of_var_eq hc₁ hvar Q hv'_pos hQeq⟩
  have hind : ∀ (d : ℕ) (Q : CellChildMixture T),
      j_max - Q.level ≤ d →
      v' ≤ (∫ x : ℝ, (x - ∫ y : ℝ, y ∂Q.toMeasure) ^ 2 ∂Q.toMeasure) →
      Goal Q := by
    intro d
    induction d with
    | zero =>
      intro Q hd hQvar
      have hlt := hlevel_lt Q hQvar
      omega
    | succ d ih_level =>
      have hinner : ∀ (k : ℕ) (Q : CellChildMixture T),
          j_max - Q.level ≤ d + 1 →
          (Finset.univ.filter (fun c => 0 < Q.weights c)).card = k →
          v' ≤ (∫ x : ℝ, (x - ∫ y : ℝ, y ∂Q.toMeasure) ^ 2 ∂Q.toMeasure) →
          Goal Q := by
        intro k
        induction k using Nat.strong_induction_on with
        | _ k ih_supp =>
          intro Q hd hk_card hQvar
          rcases eq_or_lt_of_le hQvar with hQeq | hQgt
          · exact htriv Q hQeq.symm
          · by_cases hk0 : k = 0
            · exfalso
              rw [hk0, Finset.card_eq_zero] at hk_card
              have hall0 : ∀ c, Q.weights c = 0 := by
                intro c
                have hnot : c ∉ Finset.univ.filter (fun c => 0 < Q.weights c) := by
                  rw [hk_card]; exact Finset.notMem_empty c
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnot
                exact le_antisymm hnot (Q.weights_nonneg c)
              have hsum0 : (∑ c, Q.weights c) = 0 := Finset.sum_eq_zero fun c _ => hall0 c
              linarith [Q.weights_sum]
            · by_cases hk1 : k = 1
              · rw [hk1] at hk_card
                obtain ⟨c₀, hc₀⟩ := Finset.card_eq_one.mp hk_card
                have hw0 : ∀ c, c ≠ c₀ → Q.weights c = 0 := by
                  intro c hne
                  have hnot : c ∉ Finset.univ.filter (fun c => 0 < Q.weights c) := by
                    rw [hc₀, Finset.mem_singleton]; exact hne
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnot
                  exact le_antisymm hnot (Q.weights_nonneg c)
                have hwc₀ : Q.weights c₀ = 1 := by
                  rw [← Q.weights_sum]
                  exact (Finset.sum_eq_single c₀ (fun c _ hc => hw0 c hc)
                    (fun h => (h (Finset.mem_univ c₀)).elim)).symm
                have hQ_eq : Q.toMeasure = T.condMeasure (Q.level + 1) c₀ := by
                  rw [CellChildMixture.toMeasure,
                    Finset.sum_eq_single c₀ (fun c _ hc => by rw [hw0 c hc, ENNReal.ofReal_zero, zero_smul])
                      (fun h => (h (Finset.mem_univ c₀)).elim),
                    hwc₀, ENNReal.ofReal_one, one_smul]
                let Q' := expandCell T h (Q.level + 1) c₀
                have hQ'_meas : Q'.toMeasure = Q.toMeasure := by
                  rw [expandCell_toMeasure, ← hQ_eq]
                have hQ'_var : v' ≤ ∫ x : ℝ, (x - ∫ y : ℝ, y ∂Q'.toMeasure) ^ 2 ∂Q'.toMeasure := by
                  rw [hQ'_meas]; exact hQvar
                have hQ'_lt : Q.level < j_max := hlevel_lt Q hQvar
                have hd' : j_max - Q'.level ≤ d := by
                  change j_max - (Q.level + 1) ≤ d
                  omega
                obtain ⟨N, w, out, h1, h2, h3, h4, h5, h6⟩ := ih_level Q' hd' hQ'_var
                exact ⟨N, w, out, h1, h2, h3.trans hQ'_meas, h4, h5, h6⟩
              · have hk2 : 2 ≤ (Finset.univ.filter (fun c => 0 < Q.weights c)).card := by omega
                let m_c : Fin (T.n (Q.level + 1)) → ℝ :=
                  fun c => ∫ x : ℝ, x ∂(T.condMeasure (Q.level + 1) c)
                let v_c : Fin (T.n (Q.level + 1)) → ℝ :=
                  fun c => ∫ x : ℝ, (x - m_c c) ^ 2 ∂(T.condMeasure (Q.level + 1) c)
                have hv_nn : ∀ c, 0 ≤ v_c c := fun c => integral_nonneg fun _ => sq_nonneg _
                have hQ_vf := (cellChildMixture_mean_and_var hprob Q).2
                have hgt_sum : v' < ∑ c, Q.weights c *
                    (v_c c + (m_c c - ∑ d, Q.weights d * m_c d) ^ 2) := by
                  rw [← hQ_vf]; exact hQgt
                obtain ⟨θ, p₁, p₂, hθ₀, hθ₁, hp₁_nn, hp₁_sum, hp₂_nn, hp₂_sum,
                  hsupp_zero, hcomb, hbr₁, hbr₂⟩ :=
                  barycenter_variance_split m_c v_c hv_nn Q.weights Q.weights_nonneg Q.weights_sum
                    v' hgt_sum hk2
                let Q₁ : CellChildMixture T := {
                  level := Q.level
                  parentCell := Q.parentCell
                  weights := p₁
                  weights_nonneg := hp₁_nn
                  weights_supp := fun c hc => (hsupp_zero c (Q.weights_supp c hc)).1
                  weights_sum := hp₁_sum
                }
                let Q₂ : CellChildMixture T := {
                  level := Q.level
                  parentCell := Q.parentCell
                  weights := p₂
                  weights_nonneg := hp₂_nn
                  weights_supp := fun c hc => (hsupp_zero c (Q.weights_supp c hc)).2
                  weights_sum := hp₂_sum
                }
                have hQ₁_vf := (cellChildMixture_mean_and_var hprob Q₁).2
                have hQ₂_vf := (cellChildMixture_mean_and_var hprob Q₂).2
                have hGoal₁ : Goal Q₁ := by
                  rcases hbr₁ with heq | ⟨hle, hlt⟩
                  · exact htriv Q₁ (hQ₁_vf.trans heq)
                  · rw [hk_card] at hlt
                    exact ih_supp _ hlt Q₁ hd rfl (by rw [hQ₁_vf]; exact hle)
                have hGoal₂ : Goal Q₂ := by
                  rcases hbr₂ with heq | ⟨hle, hlt⟩
                  · exact htriv Q₂ (hQ₂_vf.trans heq)
                  · rw [hk_card] at hlt
                    exact ih_supp _ hlt Q₂ hd rfl (by rw [hQ₂_vf]; exact hle)
                obtain ⟨N₁, w₁, out₁, hw₁_pos, hw₁_sum, hdis₁, hpr₁, hvr₁, hres₁⟩ := hGoal₁
                obtain ⟨N₂, w₂, out₂, hw₂_pos, hw₂_sum, hdis₂, hpr₂, hvr₂, hres₂⟩ := hGoal₂
                have hQ_split : ENNReal.ofReal θ • Q₁.toMeasure +
                    ENNReal.ofReal (1 - θ) • Q₂.toMeasure = Q.toMeasure := by
                  simp only [CellChildMixture.toMeasure, Q₁, Q₂, Finset.smul_sum,
                    ← Finset.sum_add_distrib]
                  refine Finset.sum_congr rfl fun c _ => ?_
                  rw [← mul_smul, ← mul_smul, ← add_smul,
                    ← ENNReal.ofReal_mul (le_of_lt hθ₀),
                    ← ENNReal.ofReal_mul (by linarith),
                    ← ENNReal.ofReal_add (mul_nonneg (le_of_lt hθ₀) (hp₁_nn c))
                      (mul_nonneg (by linarith) (hp₂_nn c)),
                    ← hcomb c]
                refine ⟨N₁ + N₂,
                  Fin.addCases (fun i => θ * w₁ i) (fun j => (1 - θ) * w₂ j),
                  Fin.addCases out₁ out₂, ?_, ?_, ?_, ?_, ?_, ?_⟩
                · intro a
                  refine Fin.addCases (fun i => ?_) (fun j => ?_) a
                  · simp only [Fin.addCases_left]; exact mul_pos hθ₀ (hw₁_pos i)
                  · simp only [Fin.addCases_right]; exact mul_pos (by linarith) (hw₂_pos j)
                · rw [Fin.sum_univ_add]
                  simp only [Fin.addCases_left, Fin.addCases_right, ← Finset.mul_sum,
                    hw₁_sum, hw₂_sum]
                  ring
                · rw [Fin.sum_univ_add]
                  simp only [Fin.addCases_left, Fin.addCases_right]
                  have hL : (∑ i : Fin N₁, ENNReal.ofReal (θ * w₁ i) • (out₁ i).toMeasure) =
                      ENNReal.ofReal θ • Q₁.toMeasure := by
                    rw [← hdis₁, Finset.smul_sum]
                    refine Finset.sum_congr rfl fun i _ => ?_
                    rw [ENNReal.ofReal_mul (le_of_lt hθ₀), mul_smul]
                  have hR : (∑ j : Fin N₂,
                      ENNReal.ofReal ((1 - θ) * w₂ j) • (out₂ j).toMeasure) =
                      ENNReal.ofReal (1 - θ) • Q₂.toMeasure := by
                    rw [← hdis₂, Finset.smul_sum]
                    refine Finset.sum_congr rfl fun j _ => ?_
                    rw [ENNReal.ofReal_mul (by linarith), mul_smul]
                  rw [hL, hR, hQ_split]
                · intro a
                  refine Fin.addCases (fun i => ?_) (fun j => ?_) a
                  · simp only [Fin.addCases_left]; exact hpr₁ i
                  · simp only [Fin.addCases_right]; exact hpr₂ j
                · intro a
                  refine Fin.addCases (fun i => ?_) (fun j => ?_) a
                  · simp only [Fin.addCases_left]; exact hvr₁ i
                  · simp only [Fin.addCases_right]; exact hvr₂ j
                · intro a
                  refine Fin.addCases (fun i => ?_) (fun j => ?_) a
                  · simp only [Fin.addCases_left]; exact hres₁ i
                  · simp only [Fin.addCases_right]; exact hres₂ j
      intro Q hd hQvar
      exact hinner _ Q hd rfl hQvar
  exact hind (j_max - M.level) M le_rfl hM_var

/-! ### Private helpers for Step 4 (`exists_unit_variance_disintegration_full`) -/

private structure LevelState {μ : Measure ℝ} {S : Set ℝ}
    (T : NestedCellTree μ S) (C : ℝ) (k : ℕ) where
  m : ℕ
  weight : Fin m → ℝ
  weight_pos : ∀ i, 0 < weight i
  weight_sum : (∑ i, weight i) = 1
  mix : Fin m → CellChildMixture T
  mix_prob : ∀ i, IsProbabilityMeasure (mix i).toMeasure
  mix_var : ∀ i, (∫ x : ℝ, (x - ∫ y : ℝ, y ∂(mix i).toMeasure) ^ 2 ∂(mix i).toMeasure) =
    ((4 : ℝ)⁻¹) ^ k
  mix_res : ∀ i, ∀ᵐ x ∂(mix i).toMeasure,
    |x - ∫ y : ℝ, y ∂(mix i).toMeasure| ≤ C * Real.sqrt (((4 : ℝ)⁻¹) ^ k)

private structure LevelStep {μ : Measure ℝ} {S : Set ℝ}
    {T : NestedCellTree μ S} {C : ℝ} {k : ℕ}
    (L : LevelState T C k) (L' : LevelState T C (k + 1)) where
  parent : Fin L'.m → Fin L.m
  weight_refine : ∀ p : Fin L.m,
    (∑ c ∈ Finset.univ.filter (fun c => parent c = p), L'.weight c) = L.weight p
  disint_refine : ∀ p : Fin L.m,
    (∑ c ∈ Finset.univ.filter (fun c => parent c = p),
      ENNReal.ofReal (L'.weight c) • (L'.mix c).toMeasure) =
      ENNReal.ofReal (L.weight p) • (L.mix p).toMeasure

private lemma sum_filter_equiv_sigma {α M : Type*} [Fintype α] [DecidableEq α]
    {N : α → ℕ} {m' : ℕ} (e : Fin m' ≃ Σ p : α, Fin (N p))
    [AddCommMonoid M] (f : (Σ p : α, Fin (N p)) → M) (p : α) :
    (∑ c ∈ Finset.univ.filter (fun c => (e c).1 = p), f (e c)) =
      ∑ a : Fin (N p), f ⟨p, a⟩ := by
  symm
  refine Finset.sum_bij (fun (a : Fin (N p)) _ => e.symm ⟨p, a⟩) ?_ ?_ ?_ ?_
  · intro a _; simp
  · intro a₁ _ a₂ _ h
    have h' : (⟨p, a₁⟩ : Σ q : α, Fin (N q)) = ⟨p, a₂⟩ := by
      simpa using congrArg e h
    simpa using h'
  · intro c hc
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
    rcases he : e c with ⟨p', a⟩
    rw [he] at hc
    dsimp only at hc
    subst hc
    exact ⟨a, Finset.mem_univ _, by rw [← he, Equiv.symm_apply_apply]⟩
  · intro a _; simp

private noncomputable def advanceLevel {μ : Measure ℝ} {S : Set ℝ}
    (h : FractalDisorderLaw μ S) (T : NestedCellTree μ S)
    {c₁ C : ℝ} (hc₁ : 0 < c₁) (hC_ge : 64 / Real.sqrt c₁ ≤ C)
    (hvar : ∀ j (i : Fin (T.n j)),
      IsProbabilityMeasure (T.condMeasure j i) ∧
      let rj := (16 : ℝ)⁻¹ ^ j * Metric.diam S
      let m := ∫ x : ℝ, x ∂(T.condMeasure j i)
      c₁ * rj ^ 2 ≤ (∫ x : ℝ, (x - m) ^ 2 ∂(T.condMeasure j i)) ∧
      (∫ x : ℝ, (x - m) ^ 2 ∂(T.condMeasure j i)) ≤ 4 * rj ^ 2)
    {k : ℕ} (L : LevelState T C k) :
    (L' : LevelState T C (k + 1)) × LevelStep L L' := by
  have hv'_pos : (0 : ℝ) < ((4 : ℝ)⁻¹) ^ (k + 1) := pow_pos (by norm_num) (k + 1)
  have hstep : ∀ p : Fin L.m,
      ∃ (N : ℕ) (w : Fin N → ℝ) (out : Fin N → CellChildMixture T),
        (∀ a, 0 < w a) ∧
        (∑ a, w a) = 1 ∧
        (∑ a, ENNReal.ofReal (w a) • (out a).toMeasure) = (L.mix p).toMeasure ∧
        (∀ a, IsProbabilityMeasure (out a).toMeasure) ∧
        (∀ a, (∫ x : ℝ, (x - ∫ y : ℝ, y ∂(out a).toMeasure) ^ 2 ∂(out a).toMeasure) =
          ((4 : ℝ)⁻¹) ^ (k + 1)) ∧
        (∀ a, ∀ᵐ x ∂(out a).toMeasure,
          |x - ∫ y : ℝ, y ∂(out a).toMeasure| ≤
            (64 / Real.sqrt c₁) * Real.sqrt (((4 : ℝ)⁻¹) ^ (k + 1))) := by
    intro p
    have hle : ((4 : ℝ)⁻¹) ^ (k + 1) ≤
        ∫ x : ℝ, (x - ∫ y : ℝ, y ∂(L.mix p).toMeasure) ^ 2 ∂(L.mix p).toMeasure := by
      rw [L.mix_var p, pow_succ]
      have hnn : (0 : ℝ) ≤ ((4 : ℝ)⁻¹) ^ k := by positivity
      linarith
    exact refine_cell_mixture_to_target h T hc₁ hvar (L.mix p) hv'_pos hle
  let N : Fin L.m → ℕ := fun p => (hstep p).choose
  let w : ∀ p : Fin L.m, Fin (N p) → ℝ := fun p => (hstep p).choose_spec.choose
  let out : ∀ p : Fin L.m, Fin (N p) → CellChildMixture T :=
    fun p => (hstep p).choose_spec.choose_spec.choose
  have hspec : ∀ p : Fin L.m,
      (∀ a, 0 < w p a) ∧
      (∑ a, w p a) = 1 ∧
      (∑ a, ENNReal.ofReal (w p a) • (out p a).toMeasure) = (L.mix p).toMeasure ∧
      (∀ a, IsProbabilityMeasure (out p a).toMeasure) ∧
      (∀ a, (∫ x : ℝ, (x - ∫ y : ℝ, y ∂(out p a).toMeasure) ^ 2 ∂(out p a).toMeasure) =
        ((4 : ℝ)⁻¹) ^ (k + 1)) ∧
      (∀ a, ∀ᵐ x ∂(out p a).toMeasure,
        |x - ∫ y : ℝ, y ∂(out p a).toMeasure| ≤
          (64 / Real.sqrt c₁) * Real.sqrt (((4 : ℝ)⁻¹) ^ (k + 1))) :=
    fun p => (hstep p).choose_spec.choose_spec.choose_spec
  let Idx := Σ p : Fin L.m, Fin (N p)
  let m' : ℕ := Fintype.card Idx
  let e : Fin m' ≃ Idx := (Fintype.equivFin Idx).symm
  let parent : Fin m' → Fin L.m := fun c => (e c).1
  let weight' : Fin m' → ℝ := fun c => L.weight (e c).1 * w (e c).1 (e c).2
  let mix' : Fin m' → CellChildMixture T := fun c => out (e c).1 (e c).2
  have hweight_refine : ∀ p : Fin L.m,
      (∑ c ∈ Finset.univ.filter (fun c => parent c = p), weight' c) = L.weight p := by
    intro p
    have h1 := sum_filter_equiv_sigma e (fun x : Idx => L.weight x.1 * w x.1 x.2) p
    dsimp only [parent, weight']
    rw [h1]
    dsimp only
    rw [← Finset.mul_sum, (hspec p).2.1, mul_one]
  have hweight_sum : (∑ c : Fin m', weight' c) = 1 := by
    calc (∑ c : Fin m', weight' c)
        = ∑ p : Fin L.m, ∑ c ∈ Finset.univ.filter (fun c => parent c = p), weight' c := by
            rw [← Finset.sum_fiberwise_of_maps_to (g := parent) (fun _ _ => Finset.mem_univ _)]
      _ = ∑ p : Fin L.m, L.weight p := Finset.sum_congr rfl fun p _ => hweight_refine p
      _ = 1 := L.weight_sum
  have hdisint_refine : ∀ p : Fin L.m,
      (∑ c ∈ Finset.univ.filter (fun c => parent c = p),
        ENNReal.ofReal (weight' c) • (mix' c).toMeasure) =
        ENNReal.ofReal (L.weight p) • (L.mix p).toMeasure := by
    intro p
    have h1 := sum_filter_equiv_sigma e
      (fun x : Idx => ENNReal.ofReal (L.weight x.1 * w x.1 x.2) • (out x.1 x.2).toMeasure) p
    dsimp only [parent, weight', mix']
    rw [h1]
    have h2 : (∑ a : Fin (N p), ENNReal.ofReal (L.weight p * w p a) • (out p a).toMeasure) =
        ENNReal.ofReal (L.weight p) • ∑ a : Fin (N p), ENNReal.ofReal (w p a) • (out p a).toMeasure := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [ENNReal.ofReal_mul (le_of_lt (L.weight_pos p)), mul_smul]
    rw [h2, (hspec p).2.2.1]
  let L' : LevelState T C (k + 1) := {
    m := m'
    weight := weight'
    weight_pos := fun c => mul_pos (L.weight_pos (e c).1) ((hspec (e c).1).1 (e c).2)
    weight_sum := hweight_sum
    mix := mix'
    mix_prob := fun c => (hspec (e c).1).2.2.2.1 (e c).2
    mix_var := fun c => (hspec (e c).1).2.2.2.2.1 (e c).2
    mix_res := fun c => by
      filter_upwards [(hspec (e c).1).2.2.2.2.2 (e c).2] with x hx
      exact hx.trans (mul_le_mul_of_nonneg_right hC_ge (Real.sqrt_nonneg _))
  }
  exact ⟨L', {
    parent := parent
    weight_refine := hweight_refine
    disint_refine := hdisint_refine
  }⟩

/-- Step 4: Full unconditional existence of a unit-scale `VarianceLevelDisintegration μ 1 C`
for any `FractalDisorderLaw μ S` (completing Lemma 1.2). -/
theorem exists_unit_variance_disintegration_full {μ : Measure ℝ} {S : Set ℝ}
    (h : FractalDisorderLaw μ S) :
    ∃ C : ℝ, 0 < C ∧ Nonempty (VarianceLevelDisintegration μ 1 C) := by
  obtain ⟨T⟩ := exists_nested_cell_tree h
  obtain ⟨c₁, hc₁, hvar⟩ := cell_condLaw_variance_bounds h T
  have hprob : ∀ j i, IsProbabilityMeasure (T.condMeasure j i) := fun j i => (hvar j i).1
  let C : ℝ := max (64 / Real.sqrt c₁) (4 * Metric.diam S)
  have hC_pos : 0 < C := lt_of_lt_of_le (by have := h.diam_pos; positivity) (le_max_right _ _)
  have hC_ge₁ : 64 / Real.sqrt c₁ ≤ C := le_max_left _ _
  have hC_ge₂ : 4 * Metric.diam S ≤ C := le_max_right _ _
  let i₀ : Fin (T.n 0) := ⟨0, by rw [T.n_zero]; omega⟩
  let M₀ : CellChildMixture T := expandCell T h 0 i₀
  have hM₀_eq : M₀.toMeasure = μ := by
    rw [expandCell_toMeasure, condMeasure_zero_eq h T i₀]
  have hM₀_var : (∫ x : ℝ, (x - ∫ y : ℝ, y ∂M₀.toMeasure) ^ 2 ∂M₀.toMeasure) = ((4 : ℝ)⁻¹) ^ 0 := by
    rw [hM₀_eq, h.mean_zero]
    simpa using h.var_one
  have hM₀_res : ∀ᵐ x ∂M₀.toMeasure,
      |x - ∫ y : ℝ, y ∂M₀.toMeasure| ≤ C * Real.sqrt (((4 : ℝ)⁻¹) ^ 0) := by
    filter_upwards [cellChildMixture_ae_residual hprob M₀] with x hx
    have h1 : 4 * ((16 : ℝ)⁻¹ ^ M₀.level * Metric.diam S) = 4 * Metric.diam S := by
      simp [M₀, expandCell]
    have h2 : C * Real.sqrt (((4 : ℝ)⁻¹) ^ 0) = C := by simp
    rw [h1] at hx
    rw [h2]
    exact hx.trans hC_ge₂
  let L₀ : LevelState T C 0 := {
    m := 1
    weight := fun _ => 1
    weight_pos := fun _ => zero_lt_one
    weight_sum := by simp
    mix := fun _ => M₀
    mix_prob := fun _ => by rw [hM₀_eq]; exact h.prob
    mix_var := fun _ => hM₀_var
    mix_res := fun _ => hM₀_res
  }
  let seq : ∀ k : ℕ, LevelState T C k :=
    Nat.rec L₀ (fun _ L => (advanceLevel h T hc₁ hC_ge₁ hvar L).1)
  let step : ∀ k : ℕ, LevelStep (seq k) (seq (k + 1)) :=
    fun k => (advanceLevel h T hc₁ hC_ge₁ hvar (seq k)).2
  refine ⟨C, hC_pos, ⟨{
    m := fun k => (seq k).m
    m_zero := rfl
    parent := fun k => (step k).parent
    weight := fun k => (seq k).weight
    weight_nonneg := fun k i => le_of_lt ((seq k).weight_pos i)
    weight_sum_one := fun k => (seq k).weight_sum
    weight_refine := fun k p => (step k).weight_refine p
    condLaw := fun k i => ((seq k).mix i).toMeasure
    condLaw_prob := fun k i => (seq k).mix_prob i
    disint_zero := fun _ => hM₀_eq
    disint_refine := fun k p => (step k).disint_refine p
    condMean := fun k i => ∫ x : ℝ, x ∂((seq k).mix i).toMeasure
    condMean_eq := fun _ _ => rfl
    condVar_eq := fun k i _ => by rw [(seq k).mix_var i]; ring
    residual_bound := fun k i _ => by simpa only [one_pow, one_mul] using (seq k).mix_res i
  }⟩⟩

/-- **Lemma 1.2** (`lem:variancelevels`, Section 1 of the paper):
for any `FractalDisorderLaw μ S`, there exist law-only constants `C > 0`, `C_F > 0`, and
`0 < α_F ≤ 1` (independent of the coupling `lam > 0`) such that for every `lam > 0`,
the scaled site law `μV = μ.map (lam * ·)` admits a finite-branching
`VarianceLevelDisintegration μV lam C` and satisfies `HasFrostmanBound μV (C_F / lam ^ α_F) α_F`. -/
theorem lemma_1_2_variance_levels {μ : Measure ℝ} {S : Set ℝ}
    (h : FractalDisorderLaw μ S) :
    ∃ (C C_F α_F : ℝ), 0 < C ∧ 0 < C_F ∧ 0 < α_F ∧ α_F ≤ 1 ∧
      ∀ {lam : ℝ}, 0 < lam →
        let μV := μ.map (fun x : ℝ => lam * x)
        Nonempty (VarianceLevelDisintegration μV lam C) ∧
        HasFrostmanBound μV (C_F / lam ^ α_F) α_F := by
  haveI := h.prob
  obtain ⟨C, hC, ⟨D₁⟩⟩ := exists_unit_variance_disintegration_full h
  obtain ⟨C_F, α_F, hF⟩ := frostman_of_fractalDisorderLaw h
  exact ⟨C, C_F, α_F, hC, hF.1, hF.2.1, hF.2.2.1, fun {lam} hlam =>
    ⟨scale_varianceLevelDisintegration hlam D₁, hasFrostmanBound_map_mul hF hlam⟩⟩

/-- **Lemma 1.2 (full bundled statement including increment moments)** (`lem:variancelevels`,
Section 1 of the paper): packages the variance-level disintegration,
the scaled Frostman power bound, and the inline increment mean/variance/diameter clauses
(`E[ΔU_k | F_k] = 0`, `Var(ΔU_k | F_k) = (3/4) σ_k`, `|ΔU_k| ≤ 2 C √σ_k`). -/
theorem lemma_1_2_variance_levels_full {μ : Measure ℝ} {S : Set ℝ}
    (h : FractalDisorderLaw μ S) :
    ∃ (C C_F α_F : ℝ), 0 < C ∧ 0 < C_F ∧ 0 < α_F ∧ α_F ≤ 1 ∧
      ∀ {lam : ℝ}, 0 < lam →
        let μV := μ.map (fun x : ℝ => lam * x)
        HasFrostmanBound μV (C_F / lam ^ α_F) α_F ∧
        ∃ D : VarianceLevelDisintegration μV lam C,
          ∀ (k : ℕ) (p : Fin (D.m k)), 0 < D.weight k p →
            let children := Finset.univ.filter (fun c : Fin (D.m (k + 1)) => D.parent k c = p)
            let σk := lam ^ 2 * ((4 : ℝ)⁻¹) ^ k
            (∑ c ∈ children, (D.weight (k + 1) c / D.weight k p) *
              (D.condMean (k + 1) c - D.condMean k p) = 0) ∧
            (∑ c ∈ children, (D.weight (k + 1) c / D.weight k p) *
              (D.condMean (k + 1) c - D.condMean k p) ^ 2 = (3 / 4 : ℝ) * σk) ∧
            (∀ c ∈ children, 0 < D.weight (k + 1) c →
              |D.condMean (k + 1) c - D.condMean k p| ≤ 2 * C * Real.sqrt σk) := by
  obtain ⟨C, C_F, α_F, hC, hCF, hα0, hα1, hmain⟩ := lemma_1_2_variance_levels h
  refine ⟨C, C_F, α_F, hC, hCF, hα0, hα1, fun {lam} hlam => ?_⟩
  obtain ⟨⟨D⟩, hF⟩ := hmain hlam
  have hsupp : ∃ R : ℝ, ∀ k i, 0 < D.weight k i → ∀ᵐ x ∂(D.condLaw k i), |x| ≤ R := by
    have _ := h.prob
    obtain ⟨R₀, hR₀⟩ := h.compact_supp.isBounded.subset_closedBall 0
    have hμV_bdd : ∀ᵐ y ∂(μ.map (fun x : ℝ => lam * x)), |y| ≤ lam * max R₀ 0 := by
      have hf_meas : Measurable (fun x : ℝ => lam * x) := measurable_const.mul measurable_id
      have hset : MeasurableSet {y : ℝ | |y| ≤ lam * max R₀ 0} :=
        (isClosed_le continuous_abs continuous_const).measurableSet
      rw [ae_map_iff hf_meas.aemeasurable hset]
      have haeS : ∀ᵐ x ∂μ, x ∈ S := by rw [ae_iff]; exact h.ae_mem
      filter_upwards [haeS] with x hx
      have hxb := hR₀ hx
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hxb
      change |lam * x| ≤ lam * max R₀ 0
      rw [abs_mul, abs_of_pos hlam]
      exact mul_le_mul_of_nonneg_left (le_trans hxb (le_max_left R₀ 0)) (le_of_lt hlam)
    have hle_root : ∀ k (i : Fin (D.m k)),
        ENNReal.ofReal (D.weight k i) • D.condLaw k i ≤ μ.map (fun x : ℝ => lam * x) := by
      intro k
      induction k with
      | zero =>
          intro i s
          rw [D.disint_zero i, Measure.smul_apply, smul_eq_mul]
          have hw : D.weight 0 i ≤ 1 := by
            rw [← D.weight_sum_one 0]
            exact Finset.single_le_sum (fun j _ => D.weight_nonneg 0 j) (Finset.mem_univ i)
          have h1 : ENNReal.ofReal (D.weight 0 i) ≤ 1 := by
            rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hw
          calc ENNReal.ofReal (D.weight 0 i) * (μ.map (fun x => lam * x)) s
              ≤ 1 * (μ.map (fun x => lam * x)) s := mul_le_mul_of_nonneg_right h1 zero_le
            _ = (μ.map (fun x => lam * x)) s := one_mul _
      | succ k ih =>
          intro c s
          let p := D.parent k c
          have hmem : c ∈ Finset.univ.filter (fun c' => D.parent k c' = p) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ c, rfl⟩
          have hstep : (ENNReal.ofReal (D.weight (k + 1) c) • D.condLaw (k + 1) c) s ≤
              (ENNReal.ofReal (D.weight k p) • D.condLaw k p) s := by
            rw [← D.disint_refine k p, Measure.finsetSum_apply]
            exact Finset.single_le_sum
              (f := fun c' => (ENNReal.ofReal (D.weight (k + 1) c') • D.condLaw (k + 1) c') s)
              (fun _ _ => zero_le) hmem
          exact le_trans hstep (ih p s)
    refine ⟨lam * max R₀ 0, fun k i hi => ?_⟩
    rw [ae_iff] at hμV_bdd ⊢
    have hle := hle_root k i {x | ¬ |x| ≤ lam * max R₀ 0}
    rw [hμV_bdd] at hle
    have h0 : (ENNReal.ofReal (D.weight k i) • D.condLaw k i) {x | ¬ |x| ≤ lam * max R₀ 0} = 0 :=
      le_antisymm hle zero_le
    simp only [Measure.smul_apply, smul_eq_mul, mul_eq_zero] at h0
    exact h0.resolve_left (ne_of_gt (ENNReal.ofReal_pos.mpr hi))
  exact ⟨hF, D, fun k p hp => variance_level_increment_moments hlam (le_of_lt hC) D hsupp k p hp⟩

/-- **Additive convolution preserves Frostman regularity** (eq. (1.2) and §2.3 of the paper,
comparison-law smoothing check): if `μ` satisfies `HasFrostmanBound μ C_F α_F` and `ν` is any
probability measure on `ℝ` (e.g., an independent Gaussian suffix or discrete prefix), then the
independent sum law `(μ.prod ν).map (fun p => p.1 + p.2)` satisfies `HasFrostmanBound` with the
exact same constants `(C_F, α_F)`. -/
theorem hasFrostmanBound_map_add {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {C_F α_F : ℝ} (hF : HasFrostmanBound μ C_F α_F) :
    HasFrostmanBound ((μ.prod ν).map (fun p : ℝ × ℝ => p.1 + p.2)) C_F α_F := by
  rcases hF with ⟨hC, hα0, hα1, hbound⟩
  refine ⟨hC, hα0, hα1, fun a u hu => ?_⟩
  have hmeas_add : Measurable (fun p : ℝ × ℝ => p.1 + p.2) := measurable_fst.add measurable_snd
  have hmeas_pre : MeasurableSet ((fun p : ℝ × ℝ => p.1 + p.2) ⁻¹' Metric.closedBall a u) :=
    hmeas_add Metric.isClosed_closedBall.measurableSet
  rw [Measure.map_apply hmeas_add Metric.isClosed_closedBall.measurableSet,
    Measure.prod_apply_symm hmeas_pre]
  calc
    ∫⁻ y : ℝ, μ ((fun x : ℝ => (x, y)) ⁻¹'
        ((fun p : ℝ × ℝ => p.1 + p.2) ⁻¹' Metric.closedBall a u)) ∂ν
        = ∫⁻ y : ℝ, μ (Metric.closedBall (a - y) u) ∂ν := by
          refine lintegral_congr fun y => ?_
          congr 1
          ext x
          simp only [Set.mem_preimage, Metric.mem_closedBall, Real.dist_eq]
          have hsub : x + y - a = x - (a - y) := by ring
          rw [hsub]
    _ ≤ ∫⁻ _ : ℝ, ENNReal.ofReal (C_F * u ^ α_F) ∂ν :=
          lintegral_mono fun y => hbound (a - y) u hu
    _ = ENNReal.ofReal (C_F * u ^ α_F) := by
          rw [lintegral_const, measure_univ, mul_one]

/-- Symmetric form: adding an independent probability measure on the left preserves
`HasFrostmanBound` with the exact same constants `(C_F, α_F)`. -/
theorem hasFrostmanBound_map_add_right {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {C_F α_F : ℝ} (hF : HasFrostmanBound ν C_F α_F) :
    HasFrostmanBound ((μ.prod ν).map (fun p : ℝ × ℝ => p.1 + p.2)) C_F α_F := by
  rcases hF with ⟨hC, hα0, hα1, hbound⟩
  refine ⟨hC, hα0, hα1, fun a u hu => ?_⟩
  have hmeas_add : Measurable (fun p : ℝ × ℝ => p.1 + p.2) := measurable_fst.add measurable_snd
  have hmeas_pre : MeasurableSet ((fun p : ℝ × ℝ => p.1 + p.2) ⁻¹' Metric.closedBall a u) :=
    hmeas_add Metric.isClosed_closedBall.measurableSet
  rw [Measure.map_apply hmeas_add Metric.isClosed_closedBall.measurableSet,
    Measure.prod_apply hmeas_pre]
  calc
    ∫⁻ x : ℝ, ν (Prod.mk x ⁻¹'
        ((fun p : ℝ × ℝ => p.1 + p.2) ⁻¹' Metric.closedBall a u)) ∂μ
        = ∫⁻ x : ℝ, ν (Metric.closedBall (a - x) u) ∂μ := by
          refine lintegral_congr fun x => ?_
          congr 1
          ext y
          simp only [Set.mem_preimage, Metric.mem_closedBall, Real.dist_eq]
          have hsub : x + y - a = y - (a - x) := by ring
          rw [hsub]
    _ ≤ ∫⁻ _ : ℝ, ENNReal.ofReal (C_F * u ^ α_F) ∂μ :=
          lintegral_mono fun x => hbound (a - x) u hu
    _ = ENNReal.ofReal (C_F * u ^ α_F) := by
          rw [lintegral_const, measure_univ, mul_one]

end AndersonRandomWaves
