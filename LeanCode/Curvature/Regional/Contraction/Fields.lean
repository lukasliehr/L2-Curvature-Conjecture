import Curvature.Regional.Contraction.Algebra
import Curvature.Regional.Atoms
import Curvature.ScalarRegion.Setting

/-!
# Local derivatives and the two restricted norms

Lemma `st:scalar-region:contraction`. Smoothness is needed only
near the compact set. The energy uses just the three spatial slots,
and the projected face norm uses no derivative along the generator.
-/

open Filter MeasureTheory Set Module IsManifold
open scoped ENNReal Manifold ContDiff Topology Real
noncomputable section

namespace Curvature.Regional.Contraction
open Cartan (ReferenceSlab PhaseFamily Coefficients Potential)
open ScalarRegion (cutDerivative projection SmoothNear normalEntry)
open WeylArray (epsilon)
open Angular (Sphere σ)
open Harmonic (X)
open Temporal (Leaf)
open Connection (Setting)

local notation "S" => 𝓘(ℝ,X)

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M}
    {t : M → ℝ} {C : Setting I g t} {K : Type*} {z : K → M → ℝ} {D : Set M}

def gradient (C : Setting I g t) (z : K → M → ℝ) (p : M) (l : K) := C.d (z l) p

theorem gradient_continuous (C : Setting I g t) (hz : SmoothNear I D z) (l : K) (i : Spatial) :
    ContinuousOn (fun p => gradient C z p l i) D := by
  obtain ⟨O,_,hs,he⟩ := hz
  intro p hp
  have hc := mem_extChartAt_source (I := I) p
  obtain ⟨u,U,A⟩ := he l p (hs hp) p hc
  obtain ⟨Y,W,B⟩ := C.smooth i.succ p p hc
  have hu := (A.smooth.fderiv_of_isOpen A.isOpen (by simp : (∞:ℕ∞ω)+1 ≤ (∞:ℕ∞ω))).continuousOn.continuousAt
    (A.isOpen.mem_nhds A.mem)
  have hy := B.smooth.continuousOn.continuousAt (B.isOpen.mem_nhds B.mem)
  have hχ := continuousAt_extChartAt (I := I) p
  refine ContinuousAt.continuousWithinAt (((hu.clm_apply hy).comp hχ).congr ?_)
  filter_upwards [extChartAt_source_mem_nhds (I := I) p,
    hχ.preimage_mem_nhds (A.isOpen.mem_nhds A.mem),
    hχ.preimage_mem_nhds (B.isOpen.mem_nhds B.mem)] with q hq hU hW
  change fderiv ℝ u (extChartAt I p q) (Y (extChartAt I p q)) =
    mvfderiv I (z l) q (C.e i.succ q)
  rw [A.deriv hq hU,ContinuousLinearMap.comp_apply,B.eval hq hW]
  rfl

theorem pair_continuous (C : Setting I g t) (hz : SmoothNear I D z)
    {x : M → Spatial → ℝ} (hx : ∀ i, ContinuousOn (fun p => x p i) D) :
    ContinuousOn (fun p => pair (x p) (gradient C z p)) D := by
  apply Continuous.comp_continuousOn (PiLp.continuous_toLp 2 _)
  exact continuousOn_pi.mpr fun l =>
    continuousOn_finsetSum _ fun i _ => (hx i).mul (gradient_continuous C hz l i)

theorem weights_continuous (C : Setting I g t) (hz : SmoothNear I D z)
    (k : Spatial) (i : Slot) :
    ContinuousOn (fun p => weights k (gradient C z p) i) D := by
  cases i using Fin.cases with
  | zero => exact continuousOn_const
  | succ j =>
    exact pair_continuous C hz (x := fun _ a => epsilon a j k) (fun _ => continuousOn_const)

variable [Fintype K]

theorem size_continuous (C : Setting I g t) (hz : SmoothNear I D z) :
    ContinuousOn (fun p => size (gradient C z p)) D :=
  (continuousOn_finsetSum _ fun l _ =>
    continuousOn_finsetSum _ fun i _ => (gradient_continuous C hz l i).pow 2).sqrt

variable {J : Time.Domain} {a : J} {b : ℝ}
    [∀ s : J, ChartedSpace X (Leaf J t s)] [∀ s : J, IsManifold S ∞ (Leaf J t s)]
    {Φ : ℝ × Leaf J t a → M} [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
    {h : ReferenceSlab C J a b Φ}
    {Γ : Type*} [MeasurableSpace Γ] {C₀ : ℝ} {ν : Measure Γ} {P : PhaseFamily h C₀ ν}

def spatialEnergy (h : ReferenceSlab C J a b Φ) (D : Set M) (z : K → M → ℝ) :=
  ⨆ s : J, eLpNorm (fun q : Leaf J t s => size (gradient C z q.val)) 2
    ((h.μ s).restrict (Subtype.val ⁻¹' D))

def projected (P : PhaseFamily h C₀ ν) (z : K → M → ℝ) (γ : Γ) (w : Sphere) (p : M) :=
  size (fun k => (cutDerivative P z γ w p k).2)

def projectedFlux (P : PhaseFamily h C₀ ν) (D : Set M) (z : K → M → ℝ) :=
  ⨆ γ, ⨆ w, ⨆ v, eLpNorm (fun q : P.faceSet γ w v => projected P z γ w q.val) 2
    ((P.faceMeasure γ w v).restrict (Subtype.val ⁻¹' D))

theorem size_le (d : K → ℝ × (Spatial → ℝ)) :
    size (fun k => (d k).2) ≤ ScalarRegion.derivativeLength d :=
  Real.sqrt_le_sqrt (Finset.sum_le_sum fun _ _ => le_add_of_nonneg_left (sq_nonneg _))

theorem spatial_le (h : ReferenceSlab C J a b Φ) (D : Set M) (z : K → M → ℝ) :
    spatialEnergy h D z ≤ ScalarRegion.energy h D z := by
  refine iSup_mono fun s => eLpNorm_mono fun q => ?_
  rw [size,ScalarRegion.partialLength,ScalarRegion.derivativeLength,
    Real.norm_of_nonneg (Real.sqrt_nonneg _),Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  exact size_le (fun k => (C.T (z k) q.val,C.d (z k) q.val))

theorem projected_le (P : PhaseFamily h C₀ ν) (D : Set M) (z : K → M → ℝ) :
    projectedFlux P D z ≤ ScalarRegion.flux D z P := by
  refine iSup_mono fun γ => iSup_mono fun w => iSup_mono fun v => eLpNorm_mono fun q => ?_
  rw [projected,size,ScalarRegion.derivativeLength,
    Real.norm_of_nonneg (Real.sqrt_nonneg _),Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  exact size_le (cutDerivative P z γ w q.val)

end Curvature.Regional.Contraction
