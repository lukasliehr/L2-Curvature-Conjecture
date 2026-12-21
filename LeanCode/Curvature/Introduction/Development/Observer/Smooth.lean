import Curvature.Introduction.Development.Observer.Lengths
import Curvature.Analysis.CompactParameter

/-!
# Smooth squared lengths of restricted ambient jets

Definition 137.41 (`st:zp-s208:observer-norms`). In an ambient chart
centred at a leaf point, take the metric and all of its curvature
slots from an open representative. The normal need only be smooth
along the leaf. The observer Gram matrix is nonsingular, including
at a cap, so its inverse entries are smooth near the centre.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ENNReal Manifold ContDiff Topology
noncomputable section

namespace Curvature.Temporal.Space
open Harmonic (X)
open Observer (chartBasis chartBasis_map)
open scoped Matrix.Norms.Operator

local notation "S" => 𝓘(ℝ,X)
local notation "R" => 𝓘(ℝ,ℝ)

private theorem inverse_entry {N ι : Type*} [TopologicalSpace N] [ChartedSpace X N]
    [Fintype ι] [DecidableEq ι] {p : N} {A : N → Matrix ι ι ℝ}
    (hA : ∀ i j, ContMDiffAt S R ∞ (fun x => A x i j) p) (hdet : (A p).det ≠ 0)
    (i j : ι) : ContMDiffAt S R ∞ (fun x => (A x)⁻¹ i j) p := by
  let L : (ι → ι → ℝ) →L[ℝ] Matrix ι ι ℝ :=
    (Matrix.ofLinearEquiv ℝ).toLinearMap.toContinuousLinearMap
  let a := fun x i j => A x i j
  have ha : ContMDiffAt S 𝓘(ℝ,ι → ι → ℝ) ∞ a p :=
    contMDiffAt_pi_space.mpr fun i => contMDiffAt_pi_space.mpr (hA i)
  have hh : ContDiffAt ℝ ∞ (fun r => (L r)⁻¹) (a p) :=
    ContDiffAt.comp (a p) (f := L) (contDiffAt_matrix_inv hdet) L.contDiff.contDiffAt
  have hi : ContDiffAt ℝ ∞ (fun r => (L r)⁻¹ i j) (a p) :=
    (Matrix.entryLinearMap ℝ ℝ i j).toContinuousLinearMap.contDiff.contDiffAt.comp (a p) hh
  exact hi.comp_contMDiffAt ha

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    [FiniteDimensional ℝ E] {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]
    {g : BilinearField I M} {t : M → ℝ} {J : Time.Domain}
    [∀ s : J, ChartedSpace X (Leaf J t s)] [∀ s : J, IsManifold S ∞ (Leaf J t s)]
    (h : Space I g J t) (s : J)

theorem smooth_observerJet_sq (j : ℕ) :
    ContMDiff S R ∞ (fun p => h.observerLength s (h.curvatureJet s j) p ^ 2) := by
  intro p
  letI := FiniteDimensional.complete ℝ E
  let a := p.val
  let χ : Leaf J t s → E := extChartAt I a ∘ inclusion J t s
  let b := finBasis ℝ E
  let n := fun q : Leaf J t s => chartD I a q.val (normal I g t q.val)
  have hx : a ∈ (extChartAt I a).source := mem_extChartAt_source _
  have hs : (inclusion J t s) ⁻¹' (extChartAt I a).source ∈ 𝓝 p :=
    (h.slab.smooth s p).continuousAt.preimage_mem_nhds (extChartAt_source_mem_nhds' hx)
  obtain ⟨G,W,B⟩ := h.slab.metric.toSmoothMetric.local_extension a a hx
  have hc : ContMDiffAt S 𝓘(ℝ,E) ∞ χ p := contMDiffAt_extChartAt.comp p (h.slab.smooth s p)
  have hn : ContMDiffAt S 𝓘(ℝ,E) ∞ n p := (h.normal_smooth s a).contMDiffAt hs
  have hw : W ∈ 𝓝 (χ p) := B.metric.isOpen.mem_nhds B.mem
  have hG := (B.metric.smooth.contDiffAt hw).contMDiffAt.comp p hc
  let Q := fun q : Leaf J t s => Matrix.of fun i k =>
    G (χ q) (b i) (b k) + 2 * G (χ q) (b i) (n q) * G (χ q) (b k) (n q)
  have hQ (i k) : ContMDiffAt S R ∞ (fun q => Q q i k) p :=
    ((hG.clm_apply contMDiffAt_const).clm_apply contMDiffAt_const).add
      ((contMDiffAt_const.mul ((hG.clm_apply contMDiffAt_const).clm_apply hn)).mul
        ((hG.clm_apply contMDiffAt_const).clm_apply hn))
  have he (q : Leaf J t s) (hq : q.val ∈ (extChartAt I a).source) (hw' : χ q ∈ W) :
      Q q = LinearMap.BilinForm.toMatrix (chartBasis b a q.val hq)
        (Observer.form (g q.val).toBilinForm (normal I g t q.val)) := by
    ext i k
    rw [LinearMap.BilinForm.toMatrix_apply,Observer.form_apply]
    simp only [ContinuousLinearMap.toBilinForm_apply,← B.eval hq hw',chartBasis_map]
    rfl
  have hd : (Q p).det ≠ 0 := by
    letI := tangent_finite I a
    rw [he p hx B.mem]
    exact (LinearMap.BilinForm.nondegenerate_iff_det_ne_zero _).mp
      (h.slab.metric.observer_nondegenerate (h.slab.unit p.val))
  let c := fun (i : Fin (4+j) → Fin (finrank ℝ E)) (q : Leaf J t s) =>
    Chart.curvatureJet G j (χ q) (fun l => b (i l))
  have hC (i) : ContMDiffAt S R ∞ (c i) p := by
    let L := ContinuousMultilinearMap.apply ℝ (fun _ : Fin (4+j) => E) ℝ (fun l => b (i l))
    exact (L.contDiff.contDiffAt.comp (χ p)
      ((B.metric.smooth_curvatureJet j).contDiffAt hw)).contMDiffAt.comp p hc
  let f := fun q => ∑ i, ∑ k, c i q * c k q * ∏ l, (Q q)⁻¹ (i l) (k l)
  have hf : ContMDiffAt S R ∞ f p := by
    refine ContMDiffAt.sum fun i _ => ContMDiffAt.sum fun k _ =>
      ((hC i).mul (hC k)).mul (ContMDiffAt.prod fun l _ => ?_)
    exact inverse_entry hQ hd _ _
  apply hf.congr_of_eventuallyEq
  filter_upwards [hs,hc.continuousAt.preimage_mem_nhds hw] with q hq hq'
  change q.val ∈ (extChartAt I a).source at hq
  change extChartAt I a q.val ∈ W at hq'
  let d := chartBasis b a q.val hq
  rw [h.observerJet_sq s j q d,SmoothMetric.observerSq,Observer.contract]
  have hh (i : Fin (4+j) → Fin (finrank ℝ E)) :
      (h.slab.metric.jet j q.val).toMultilinearMap (fun l => d (i l)) = c i q := by
    change h.slab.metric.jet j q.val (fun l => d (i l)) = _
    rw [h.slab.metric.jet_on h.atlas B j hq hq']
    simp only [d,chartBasis_map]
    rfl
  simp only [f,hh,he q hq hq',d]

theorem measurable_observerJet_sq (j : ℕ) [MeasurableSpace M] [BorelSpace M] :
    Measurable fun p => ENNReal.ofReal (h.observerLength s (h.curvatureJet s j) p ^ 2) :=
  (h.smooth_observerJet_sq s j).continuous.measurable.ennreal_ofReal

end Curvature.Temporal.Space
