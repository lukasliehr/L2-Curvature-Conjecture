import Curvature.Geometry.Distance.Speed

/-!
# Admissible paths and the infimum of lengths

For `st:geometry:riemannian-distance`, an admissible path is represented
on the real line with no conditions off the parameter interval. Its finite
subdivision is retained. The speed at every cut is assigned the value zero,
and changing a representative preserves the length integral.
-/

noncomputable section

open Set Manifold Bundle MeasureTheory
open scoped ENNReal Manifold ContDiff Topology

namespace Curvature.IsRiemannian

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M]

/-- Exactly the cuts numbered 0 through `n` are used. The piecewise smooth
condition includes derivatives within the closed piece at both endpoints. -/
structure Admissible (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    {M : Type*} [TopologicalSpace M] [ChartedSpace E M] (x y : M) where
  curve : ℝ → M
  continuous : ContinuousOn curve (Icc 0 1)
  start : curve 0 = x
  finish : curve 1 = y
  n : ℕ
  cut : ℕ → ℝ
  first : cut 0 = 0
  last : cut n = 1
  step : ∀ i < n, cut i < cut (i + 1)
  smooth : ∀ i < n, ContMDiffOn 𝓘(ℝ) 𝓘(ℝ, E) 1 curve (Icc (cut i) (cut (i + 1)))

variable {x y : M}

theorem Admissible.n_pos (P : Admissible E x y) : 0 < P.n := by
  by_contra! h
  have he := P.last
  rw [Nat.eq_zero_of_le_zero h, P.first] at he
  exact zero_ne_one he

def Admissible.single {γ : ℝ → M} (h0 : γ 0 = x) (h1 : γ 1 = y)
    (hγ : ContMDiffOn 𝓘(ℝ) 𝓘(ℝ, E) 1 γ (Icc 0 1)) : Admissible E x y where
  curve := γ
  continuous := hγ.continuousOn
  start := h0
  finish := h1
  n := 1
  cut i := i
  first := Nat.cast_zero
  last := Nat.cast_one
  step i hi := by simp
  smooth i hi := by simpa [Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hi)] using hγ

def Admissible.cuts (P : Admissible E x y) : Finset ℝ :=
  (Finset.range (P.n + 1)).image P.cut

variable [IsManifold 𝓘(ℝ, E) ∞ M]

theorem Admissible.continuous_velocity (P : Admissible E x y) {i : ℕ} (hi : i < P.n) :
    ContinuousOn (fun t ↦ TotalSpace.mk' E (P.curve t)
      (mfderivWithin 𝓘(ℝ) 𝓘(ℝ, E) P.curve (Icc (P.cut i) (P.cut (i+1))) t 1))
        (Icc (P.cut i) (P.cut (i+1))) :=
  continuousOn_velocity (P.step i hi) (P.smooth i hi)

variable [FiniteDimensional ℝ E] {g : BilinearField 𝓘(ℝ, E) M}
    (hg : IsRiemannian 𝓘(ℝ, E) g)

local notation "T" => (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)

/-- Use the manuscript's specified speed at every subdivision point. -/
def cutSpeed (P : Admissible E x y) (t : ℝ) : ℝ :=
  if t ∈ P.cuts then 0 else hg.speed P.curve t

theorem cutSpeed_zero (P : Admissible E x y) {i : ℕ} (hi : i ≤ P.n) :
    hg.cutSpeed P (P.cut i) = 0 := by
  have hc : P.cut i ∈ P.cuts :=
    Finset.mem_image_of_mem _ (Finset.mem_range.mpr (Nat.lt_succ_iff.mpr hi))
  exact if_pos hc

theorem cutSpeed_ae (P : Admissible E x y) :
    hg.cutSpeed P =ᵐ[volume] hg.speed P.curve := by
  have he : ∀ᵐ t : ℝ ∂volume, t ∉ P.cuts := by
    rw [ae_iff]
    simpa using P.cuts.finite_toSet.countable.measure_zero volume
  filter_upwards [he] with t ht using if_neg ht

theorem edist_triangle (x y z : M) :
    hg.edist x z ≤ hg.edist x y + hg.edist y z := by
  letI : RiemannianBundle T := hg.tangentMetric
  exact Manifold.riemannianEDist_triangle (I := 𝓘(ℝ, E)) (y := y)

private theorem partial_path (P : Admissible E x y) {i : ℕ} (hi : i ≤ P.n) :
    0 ≤ P.cut i ∧ IntegrableOn (hg.speed P.curve) (Icc 0 (P.cut i)) ∧
      hg.edist x (P.curve (P.cut i)) ≤ hg.elength P.curve 0 (P.cut i) := by
  induction i with
  | zero =>
    rw [P.first, P.start]
    letI : RiemannianBundle T := hg.tangentMetric
    exact ⟨le_rfl, by simp, le_trans (Manifold.riemannianEDist_self
      (I := 𝓘(ℝ, E)) (x := x)).le bot_le⟩
  | succ i ih =>
    obtain ⟨h0, hint, hdist⟩ := ih (Nat.le_of_succ_le hi)
    have hstep := (P.step i hi).le
    have hc := P.smooth i hi
    refine ⟨h0.trans hstep, ?_, ?_⟩
    · rw [← Icc_union_Icc_eq_Icc h0 hstep]
      exact hint.union (hg.integrableOn_speed hstep hc)
    · rw [← hg.elength_add _ h0 hstep]
      exact (hg.edist_triangle x (P.curve (P.cut i)) _).trans
        (add_le_add hdist (hg.edist_le_elength hstep hc))

theorem integrableOn_cutSpeed (P : Admissible E x y) :
    IntegrableOn (hg.cutSpeed P) (Icc 0 1) := by
  have hi := (hg.partial_path P (le_refl P.n)).2.1
  rw [P.last] at hi
  exact Integrable.congr hi (ae_restrict_of_ae (hg.cutSpeed_ae P).symm)

/-- Lebesgue length on the given subdivision. -/
def length (P : Admissible E x y) : ℝ := ∫ t in Icc (0 : ℝ) 1, hg.cutSpeed P t

theorem length_eq (P : Admissible E x y) :
    hg.length P = ∫ t in Icc (0 : ℝ) 1, hg.speed P.curve t :=
  integral_congr_ae (ae_restrict_of_ae (hg.cutSpeed_ae P))

theorem length_nonneg (P : Admissible E x y) : 0 ≤ hg.length P := by
  rw [hg.length_eq]
  exact integral_nonneg (hg.speed_nonneg _)

theorem elength_eq_length (P : Admissible E x y) :
    hg.elength P.curve 0 1 = ENNReal.ofReal (hg.length P) := by
  have hi := (hg.partial_path P (le_refl P.n)).2.1
  rw [P.last] at hi
  rw [hg.length_eq, hg.elength_of_integrable hi]

/-- The distance is bounded by the length of every admissible path. -/
theorem edist_le_length (P : Admissible E x y) :
    hg.edist x y ≤ ENNReal.ofReal (hg.length P) := by
  have he := (hg.partial_path P (le_refl P.n)).2.2
  rw [P.last, P.finish, hg.elength_eq_length P] at he
  exact he

theorem exists_admissible_lt {r : ℝ≥0∞} (h : hg.edist x y < r) :
    ∃ P : Admissible E x y, ENNReal.ofReal (hg.length P) < r := by
  obtain ⟨γ, h0, h1, hd, he⟩ := hg.exists_smooth_lt h
  refine ⟨Admissible.single h0 h1 hd, ?_⟩
  rw [← hg.elength_eq_length]
  exact he

/-- The `C¹` and piecewise-`C¹` infima coincide, including between distinct
components, where the path family is empty. -/
theorem edist_eq_iInf_length (x y : M) :
    hg.edist x y = ⨅ P : Admissible E x y, ENNReal.ofReal (hg.length P) := by
  refine le_antisymm (le_iInf (fun P ↦ hg.edist_le_length P)) ?_
  apply le_of_forall_gt
  intro r hr
  obtain ⟨P, hp⟩ := hg.exists_admissible_lt hr
  exact (iInf_le _ P).trans_lt hp

/-- Any two paths agreeing on the whole interval have equal lengths,
even with different cuts and arbitrary extensions outside the interval. -/
theorem length_congr (P Q : Admissible E x y) (he : EqOn P.curve Q.curve (Icc 0 1)) :
    hg.length P = hg.length Q := by
  letI : RiemannianBundle T := hg.tangentMetric
  apply (ENNReal.ofReal_eq_ofReal_iff (hg.length_nonneg P) (hg.length_nonneg Q)).mp
  rw [← hg.elength_eq_length, ← hg.elength_eq_length]
  exact pathELength_congr (I := 𝓘(ℝ, E)) he

variable [T2Space M] [PreconnectedSpace M]

omit [T2Space M] in
theorem dist_le_length (P : Admissible E x y) : hg.dist x y ≤ hg.length P :=
  ENNReal.toReal_le_of_le_ofReal (hg.length_nonneg P) (hg.edist_le_length P)

theorem exists_length_lt {r : ℝ} (h : hg.dist x y < r) :
    ∃ P : Admissible E x y, hg.length P < r := by
  have h0 : 0 ≤ hg.dist x y := ENNReal.toReal_nonneg
  have hr := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg h0).mpr h
  rw [hg.ofReal_dist] at hr
  obtain ⟨P, hP⟩ := hg.exists_admissible_lt hr
  exact ⟨P, (ENNReal.ofReal_lt_ofReal_iff (h0.trans_lt h)).mp hP⟩

include hg in
theorem admissible_nonempty (x y : M) : Nonempty (Admissible E x y) := by
  obtain ⟨P, _⟩ := hg.exists_admissible_lt (lt_top_iff_ne_top.mpr (hg.finite_edist x y))
  exact ⟨P⟩

/-- The real distance in Proposition 10.14 is the real infimum, with
nonemptiness and a lower bound proved separately. -/
theorem dist_eq_iInf_length (x y : M) :
    hg.dist x y = ⨅ P : Admissible E x y, hg.length P := by
  letI := hg.admissible_nonempty x y
  have hb : BddBelow (Set.range fun P : Admissible E x y ↦ hg.length P) :=
    ⟨0, by rintro _ ⟨P, rfl⟩; exact hg.length_nonneg P⟩
  refine le_antisymm (le_ciInf (fun P ↦ hg.dist_le_length P)) (le_of_forall_gt fun r hr ↦ ?_)
  obtain ⟨P, hP⟩ := hg.exists_length_lt hr
  exact (ciInf_le hb P).trans_lt hP

end Curvature.IsRiemannian
