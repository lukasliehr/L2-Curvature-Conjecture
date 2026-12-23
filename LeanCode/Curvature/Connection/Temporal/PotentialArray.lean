import Curvature.Connection.Temporal.Arrays
import Curvature.Connection.Temporal.PotentialEntries
import Curvature.Connection.Temporal.VacuumChart
import Curvature.Elliptic.ScalarChart.Coefficients

/-!
# Two tests of the normalized curl potential on one leaf

Lemma `st:fd038-2:potential-array`. The weak equation of the potential on every leaf is tested with
an entry `u`, its time derivative with `∂ₜ u`. The two energies bound all five leaf norms of the
potential by the sizes of the connection on the same leaf, with a constant which depends only on
the bound for these sizes.
-/

open Filter MeasureTheory Set Manifold IsManifold Matrix
open scoped ENNReal ContDiff Manifold Topology RealInnerProductSpace Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Connection.Temporal

open Harmonic (X)
open Bel (ChartSmooth)
open Optical.NormalData (Event)
open Sobolev (axis classicalGradient S₃ S₃_pos)
open Elliptic.ScalarChart (densityBound densityBound_pos lower_pos)
open Elliptic.ReferenceChart (Pair Entries lowered leafNorm)
open FrameDerivatives (quotientGradient outer quotient_bounds)

/-- The classical gradient of a quotient. -/
theorem quotient_classical {n w : X → ℝ} (hn : ContDiff ℝ ∞ n) (hl : ∀ x, 0 < n x)
    (hw : ContDiff ℝ ∞ w) : classicalGradient (fun x => (n x)⁻¹ * w x) =
      quotientGradient n w (classicalGradient w) := by
  funext x
  ext a
  have h₁ := (hn.differentiable (by simp) x).hasFDerivAt
  have h₂ := (hw.differentiable (by simp) x).hasFDerivAt
  have h₃ := ((hasDerivAt_inv (hl x).ne').comp_hasFDerivAt x h₁).fun_mul h₂
  have h := DFunLike.congr_fun h₃.fderiv (axis a)
  refine h.trans ?_
  change (n x)⁻¹ * fderiv ℝ w x (axis a) + w x * (-(n x ^ 2)⁻¹ * fderiv ℝ n x (axis a)) =
    (n x)⁻¹ * fderiv ℝ w x (axis a) - (n x ^ 2)⁻¹ * (fderiv ℝ n x (axis a) * w x)
  ring

section Bounds

variable {x y : ℝ} {p q : ℝ≥0∞}

theorem mul_ofReal (hx : 0 ≤ x) (hp : p ≤ ENNReal.ofReal x) (hq : q ≤ ENNReal.ofReal y) :
    p * q ≤ ENNReal.ofReal (x * y) :=
  (mul_le_mul' hp hq).trans_eq (ENNReal.ofReal_mul hx).symm

theorem add_ofReal (hx : 0 ≤ x) (hy : 0 ≤ y) (hp : p ≤ ENNReal.ofReal x)
    (hq : q ≤ ENNReal.ofReal y) : p + q ≤ ENNReal.ofReal (x + y) :=
  (add_le_add hp hq).trans_eq (ENNReal.ofReal_add hx hy).symm

theorem ofNat_ofReal (n : ℕ) [n.AtLeastTwo] :
    (OfNat.ofNat n : ℝ≥0∞) ≤ ENNReal.ofReal (OfNat.ofNat n) :=
  (ENNReal.ofReal_ofNat n).ge

end Bounds

/-- The bound for the energies of an entry and of its time derivative. -/
def energyCost (K : ℝ) : ℝ :=
  Elliptic.ScalarChart.lower⁻¹ * (54 * densityBound) * (5 + S₃) * K ^ 2

/-- The bound for one entry in each of the five norms. -/
def entryCost (K : ℝ) : ℝ := 100 * (1 + S₃) * K ^ 2 * (1 + energyCost K)

theorem energyCost_nonneg (K : ℝ) : 0 ≤ energyCost K := by
  have := lower_pos
  have := densityBound_pos
  have := S₃_pos
  unfold energyCost
  positivity

theorem entryCost_pos {K : ℝ} (hK : 1 ≤ K) : 0 < entryCost K := by
  have := energyCost_nonneg K
  have := S₃_pos
  unfold entryCost
  positivity

/-- The numerical step. -/
theorem entryCost_bounds {K σ : ℝ} (hK : 1 ≤ K) (h₀ : 0 ≤ σ) (h₁ : σ ≤ 1) :
    S₃ * (energyCost K * σ) ≤ entryCost K * σ ∧
    2 * (S₃ * (energyCost K * σ)) ≤ entryCost K * σ ∧
    2 * (energyCost K * σ) ≤ entryCost K * σ ∧
    2 * (2 * (energyCost K * σ) + 4 * (K * σ * (S₃ * (energyCost K * σ)))) ≤ entryCost K * σ ∧
    4 * (energyCost K * σ) + 20 * (K * σ * (energyCost K * σ + 2 * (K * σ))) ≤
      entryCost K * σ := by
  have hM := energyCost_nonneg K
  have hS := S₃_pos
  set M := energyCost K
  have hK₂ : 1 ≤ K ^ 2 := one_le_pow₀ hK
  have hK₁ : K ≤ K ^ 2 := by nlinarith
  have k₀ : M ≤ K ^ 2 * M := le_mul_of_one_le_left hM hK₂
  have k₁ : K * M ≤ K ^ 2 * M := mul_le_mul_of_nonneg_right hK₁ hM
  have k₂ : σ * σ ≤ σ := mul_le_of_le_one_right h₀ h₁
  have k₃ : 0 ≤ K ^ 2 * M := by positivity
  have he : entryCost K = 100 * (K ^ 2 + S₃ * K ^ 2 + K ^ 2 * M + S₃ * (K ^ 2 * M)) := by
    unfold entryCost
    ring
  have hb (c : ℝ) (hc : c ≤ entryCost K) : c * σ ≤ entryCost K * σ :=
    mul_le_mul_of_nonneg_right hc h₀
  have p₁ : S₃ * M ≤ S₃ * (K ^ 2 * M) := mul_le_mul_of_nonneg_left k₀ hS.le
  have p₂ : S₃ * (K * M) ≤ S₃ * (K ^ 2 * M) := mul_le_mul_of_nonneg_left k₁ hS.le
  have p₃ : 0 ≤ S₃ * K ^ 2 := by positivity
  have p₄ : 0 ≤ S₃ * (K ^ 2 * M) := by positivity
  have p₅ : 0 ≤ S₃ * (K * M) := by positivity
  have p₆ : 0 ≤ K * M := by positivity
  refine ⟨?_,?_,?_,?_,?_⟩
  · refine le_trans (le_of_eq (by ring)) (hb (S₃ * M) (by rw [he]; linarith))
  · refine le_trans (le_of_eq (by ring)) (hb (2 * (S₃ * M)) (by rw [he]; linarith))
  · refine le_trans (le_of_eq (by ring)) (hb (2 * M) (by rw [he]; linarith))
  · refine le_trans ?_ (hb (4 * M + 8 * (S₃ * (K * M))) (by rw [he]; linarith))
    have := mul_le_mul_of_nonneg_left k₂ p₅
    linarith
  · refine le_trans ?_ (hb (4 * M + 20 * (K * M) + 40 * K ^ 2) (by rw [he]; linarith))
    have := mul_le_mul_of_nonneg_left k₂ p₆
    have := mul_le_mul_of_nonneg_left k₂ (sq_nonneg K)
    linarith

/-- The absolute constant comparing the two volumes in the reference chart. -/
def chartCost : ℝ := (Elliptic.ScalarChart.comparison.{0}).choose

theorem chartCost_pos : 0 < chartCost := (Elliptic.ScalarChart.comparison.{0}).choose_spec.1

/-- The constant of the two-test lemma. -/
def potentialCost (K : ℝ) : ℝ := chartCost * (2 * Fintype.card (Fin 3 × Pair) +
  3 * Fintype.card (Fin 3 × (Fin 3 × Pair))) * entryCost K

theorem potentialCost_pos {K : ℝ} (hK : 1 ≤ K) : 0 < potentialCost K := by
  have h := entryCost_pos hK
  have hc := chartCost_pos
  have : Nonempty Pair := ⟨⟨(0,1),by decide⟩⟩
  have h₁ : (0:ℝ) < Fintype.card (Fin 3 × Pair) := by exact_mod_cast Fintype.card_pos
  unfold potentialCost
  positivity

namespace NormalProduct

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M} {t : M → ℝ}
  {C : Setting I g t} {a b : ℝ} {N : NormalProduct C a b} {B : Event → Entries (Fin 3)}
  (hB : ChartSmooth N.Ω B) {s : ℝ} (hs : s ∈ Icc a b)

section Continuity
include hB

theorem time_component (k : Fin 3 × Pair) :
    Continuous fun x => C.timeArray (B ∘ N.chart.map) (N.leafMap hs x) k := by
  rw [show (fun x => C.timeArray (B ∘ N.chart.map) (N.leafMap hs x) k) = _ from
    funext (time_leaf hB hs k)]
  exact leaf_continuous hs (time_smooth hB k)

theorem deriv_component (k : Fin 3 × (Fin 3 × Pair)) :
    Continuous fun x => C.derivArray (B ∘ N.chart.map) (N.leafMap hs x) k := by
  have h (x : X) := deriv_entry hB k.2 (N.leafMap hs x) k.1
  simp only [N.chart.map_slice] at h
  rw [show (fun x => C.derivArray (B ∘ N.chart.map) (N.leafMap hs x) k) = _ from funext h]
  exact (leaf_continuous hs (spaceGrad_smooth (component_smooth hB k.2) N.chart.unique)).inner
    (leaf_continuous hs (N.chart.smooth_frame k.1))

theorem deriv_time_component (k : Fin 3 × (Fin 3 × Pair)) :
    Continuous fun x => C.derivArray (C.timeArray (B ∘ N.chart.map)) (N.leafMap hs x) k := by
  have h (x : X) := deriv_time_entry hB k.2 (N.leafMap hs x) k.1
  simp only [N.chart.map_slice] at h
  rw [show (fun x => C.derivArray (C.timeArray (B ∘ N.chart.map)) (N.leafMap hs x) k) = _ from
    funext h]
  exact (leaf_continuous hs (spaceGrad_smooth (time_smooth hB k.2) N.chart.unique)).inner
    (leaf_continuous hs (N.chart.smooth_frame k.1))

theorem time_deriv_component (k : Fin 3 × (Fin 3 × Pair)) :
    Continuous fun x => C.timeArray (C.derivArray (B ∘ N.chart.map)) (N.leafMap hs x) k := by
  have h (x : X) := time_deriv_entry hB k.2 (N.leafMap hs x) k.1
  simp only [N.chart.map_slice] at h
  have hu := component_smooth hB k.2
  rw [show (fun x => C.timeArray (C.derivArray (B ∘ N.chart.map)) (N.leafMap hs x) k) = _ from
    funext h]
  exact (leaf_continuous hs (N.chart.smooth_n.inv fun _ hz => (N.chart.n_pos hz).ne')).mul
    (((leaf_continuous hs (spaceGrad_smooth (dot_smooth hu N.chart.unique) N.chart.unique)).inner
      (leaf_continuous hs (N.chart.smooth_frame k.1))).add
    ((leaf_continuous hs (spaceGrad_smooth hu N.chart.unique)).inner
      (leaf_continuous hs (dot_smooth (N.chart.smooth_frame k.1) N.chart.unique))))

end Continuity

section Leaf

variable (hT : N.CurlTests B) (hg : N.chart.LeafMetric s) (hl : ∀ z ∈ N.Ω, N.chart.n z ≤ 1)
  (hh : ∀ x : X, 1/2 ≤ N.chart.n (s,x)) {r : ℝ≥0∞} (hr : N.LeafInput B hs r)
  (hE : N.EnergyEntries B hs) (hab : a < b) (k : Fin 3 × Pair)
include hB hg hh hr

/-- The derivatives of one entry in terms of the two energies. -/
theorem entry_sizes (hw : eLpNorm (fun x => dot N.Ω (fun z => B z k) (s,x)) 6 volume ≤
      ENNReal.ofReal S₃ * eLpNorm (classicalGradient fun x => dot N.Ω (fun z => B z k) (s,x)) 2
        volume) (hE : N.EnergyEntries B hs) (hl : ∀ z ∈ N.Ω, N.chart.n z ≤ 1) :
    let U := eLpNorm (classicalGradient fun x => B (s,x) k) 2 volume
    let W := eLpNorm (classicalGradient fun x => dot N.Ω (fun z => B z k) (s,x)) 2 volume
    eLpNorm (fun x => C.timeArray (B ∘ N.chart.map) (N.leafMap hs x) k) 6 volume ≤
      2 * (ENNReal.ofReal S₃ * W) ∧ ∀ m,
    eLpNorm (fun x => C.derivArray (B ∘ N.chart.map) (N.leafMap hs x) (m,k)) 2 volume ≤ 2 * U ∧
    eLpNorm (fun x => C.derivArray (C.timeArray (B ∘ N.chart.map)) (N.leafMap hs x) (m,k)) 2
      volume ≤ 2 * (2 * W + 4 * (r * (ENNReal.ofReal S₃ * W))) ∧
    eLpNorm (fun x => C.timeArray (C.derivArray (B ∘ N.chart.map)) (N.leafMap hs x) (m,k)) 2
      volume ≤ 4 * W + 20 * (r * (U + 2 * r)) := by
  intro U W
  have hm := N.mem hs
  have hu := component_smooth hB k
  have hd : ChartSmooth N.Ω (dot N.Ω fun z => B z k) := dot_smooth hu N.chart.unique
  have hsq : √2 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩
  have hF (m : Fin 3) (x : X) : ‖N.chart.frame m (s,x)‖ ≤ 2 :=
    (N.chart.frame_norm hg (hm x) m).trans hsq
  have hp (x : X) : N.chart.map (N.leafMap hs x) = (s,x) := N.chart.map_slice _ x
  have hq := quotient_bounds (leaf_smooth N.chart.smooth_n hm) hh
    (leaf_continuous hs hd).aestronglyMeasurable
    (Sobolev.classicalGradient_continuous ((leaf_smooth hd hm).of_le (by simp)) :
      Continuous (classicalGradient fun x => dot N.Ω (fun z => B z k) (s,x))).aestronglyMeasurable
  have hc := quotient_classical (leaf_smooth N.chart.smooth_n hm)
    (fun x => N.chart.n_pos (hm x)) (leaf_smooth hd hm)
  refine ⟨?_,fun m => ⟨?_,?_,?_⟩⟩
  · rw [show (fun x => C.timeArray (B ∘ N.chart.map) (N.leafMap hs x) k) = _ from
      funext (time_leaf hB hs k)]
    exact hq.1.trans (mul_le_mul_right hw _)
  · refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul (c := 2)
      (g := classicalGradient fun x => B (s,x) k) (.of_forall fun x => ?_) 2).trans_eq ?_
    · rw [deriv_entry hB k,hp,spaceGrad_leaf hu hm,mul_comm]
      exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hF m x) (norm_nonneg _))
    · rw [ENNReal.ofReal_ofNat]
  · refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul (c := 2)
      (g := classicalGradient fun x => (N.chart.n (s,x))⁻¹ * dot N.Ω (fun z => B z k) (s,x))
      (.of_forall fun x => ?_) 2).trans ?_
    · rw [deriv_time_entry hB k,hp,spaceGrad_leaf (time_smooth hB k) hm,mul_comm]
      exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hF m x) (norm_nonneg _))
    · rw [ENNReal.ofReal_ofNat,hc]
      exact mul_le_mul_right (hq.2.trans (add_le_add_right (mul_le_mul_right
        (mul_le_mul' hr.lapse hw) _) _)) _
  · have cu : Continuous (classicalGradient fun x => B (s,x) k) :=
      Sobolev.classicalGradient_continuous ((leaf_smooth hu hm).of_le (by simp))
    have cw : Continuous (classicalGradient fun x => dot N.Ω (fun z => B z k) (s,x)) :=
      Sobolev.classicalGradient_continuous ((leaf_smooth hd hm).of_le (by simp))
    have hS := hr.sizes
    have h₆ : eLpNorm (classicalGradient fun x => B (s,x) k) 6 volume ≤ 2 * r := by
      refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul (c := 2)
        (g := fun x => C.derivArray (B ∘ N.chart.map) (N.leafMap hs x))
        (.of_forall fun x => ?_) 6).trans ?_
      · rw [spaceGrad_leaf hu hm]
        exact gradient_le_deriv hB k hg (hp x)
      · rw [ENNReal.ofReal_ofNat]
        exact mul_le_mul_right hr.frame _
    have m₆ : MemLp (classicalGradient fun x => B (s,x) k) 6 volume :=
      ⟨cu.aestronglyMeasurable,h₆.trans_lt (ENNReal.mul_lt_top (by simp) hr.finite.lt_top)⟩
    have h₃ : eLpNorm (fun x => ‖classicalGradient (fun x => B (s,x) k) x‖) 3 volume ≤
        U + 2 * r :=
      (eLpNorm_norm _).trans_le ((LeafEquation.third_norm (hE k).2.1 m₆).trans
        (add_le_add_right h₆ _))
    have hsum := (eLpNorm_add_le hS.space hS.time (p := 6) (by norm_num)).trans
      (add_le_add hS.six hS.temporal)
    have hprod := (LeafEquation.scalar_product LeafEquation.exponents.2.2
      (hS.space.add hS.time) cu.norm.aestronglyMeasurable).trans (mul_le_mul' hsum h₃)
    refine (eLpNorm_mono_real (g := fun x =>
      4 * ‖classicalGradient (fun x => dot N.Ω (fun z => B z k) (s,x)) x‖ +
      10 * ((‖C.spatialEntries (N.leafMap hs x)‖ + ‖C.temporalEntries (N.leafMap hs x)‖) *
        ‖classicalGradient (fun x => B (s,x) k) x‖)) fun x => ?_).trans ?_
    · have hz := N.chart.sizes (N.leafMap hs x) (hl _ (N.chart.mem _))
      rw [hp] at hz
      have hD := N.chart.frame_dot_le hg (hp x) (hl _ (hm x)) hz m
      rw [time_deriv_entry hB k,hp,← spaceGrad_leaf hu hm,← spaceGrad_leaf hd hm,norm_mul,
        norm_inv,Real.norm_of_nonneg (N.chart.n_pos (hm x)).le]
      have hi : (N.chart.n (s,x))⁻¹ ≤ 2 := by
        rw [inv_le_comm₀ (N.chart.n_pos (hm x)) two_pos]
        simpa using hh x
      have q₁ := (norm_inner_le_norm (𝕜 := ℝ)
        (classicalGradient (fun x => dot N.Ω (fun z => B z k) (s,x)) x)
          (N.chart.frame m (s,x))).trans (mul_le_mul_of_nonneg_left (hF m x) (norm_nonneg _))
      have q₂ := (norm_inner_le_norm (𝕜 := ℝ) (classicalGradient (fun x => B (s,x) k) x)
        (dot N.Ω (N.chart.frame m) (s,x))).trans (mul_le_mul_of_nonneg_left hD (norm_nonneg _))
      refine (mul_le_mul hi ((norm_add_le _ _).trans (add_le_add q₁ q₂)) (norm_nonneg _)
        two_pos.le).trans_eq ?_
      ring
    · refine (eLpNorm_add_le (cw.norm.const_mul 4).aestronglyMeasurable
        (((hS.space.add hS.time).mul cu.norm.aestronglyMeasurable).const_mul 10)
          one_le_two).trans ?_
      refine add_le_add ?_ ?_
      · refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul (c := 4)
          (g := classicalGradient fun x => dot N.Ω (fun z => B z k) (s,x))
          (.of_forall fun x => ?_) 2).trans_eq ?_
        · rw [norm_mul,norm_norm,Real.norm_ofNat]
        · rw [ENNReal.ofReal_ofNat]
      · refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul (c := 10)
          (g := fun x => (‖C.spatialEntries (N.leafMap hs x)‖ +
            ‖C.temporalEntries (N.leafMap hs x)‖) * ‖classicalGradient (fun x => B (s,x) k) x‖)
          (.of_forall fun x => ?_) 2).trans ?_
        · rw [norm_mul,Real.norm_ofNat]
          exact le_rfl
        · rw [ENNReal.ofReal_ofNat]
          refine (mul_le_mul_right hprod _).trans_eq ?_
          ring

end Leaf

end NormalProduct

end Curvature.Connection.Temporal
