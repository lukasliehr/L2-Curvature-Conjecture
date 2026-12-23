import Curvature.Optical.MassiveShear.Differentiation.PlanarCore
import Curvature.Optical.MassiveShear.Differentiation.Sheets
import Curvature.Optical.MassiveShear.Differentiation.Solution

/-!
# The solution of the shifted equation in the optical chart

For `st:a19-massive-shear:differentiation`. The estimate of the shifted block passes from the
parallel to the optical charts with one constant for all times, levels and angles in a compact
range. Hence the equation for the source `F_τ` has a solution which is smooth in the level, the
angle and the plane variable as a path in time, with one weight to spare in the mean and in the
supremum, together with all its derivatives.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology
noncomputable section

namespace Curvature.Optical.MassiveShear

open Differentiation (action region weighted_solution Core Weighted)
open Heat.Parameter (Time)
open Massive (W₂ block₂ spin)
open Massive.Graph (graphCost)
open Sharp (X)
open Sobolev (axis)

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 160000

/-- A real structure compatible with a complex one is its restriction. -/
theorem real_structure {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] (r : NormedSpace ℝ W)
    [IsScalarTower ℝ ℂ W] : r = NormedSpace.complexToReal :=
  NormedSpace.ext (funext fun a => funext fun x => (algebraMap_smul ℂ a x).symm)

/-- The action of complex linear coefficients on a complex fibre. -/
def coefficientL (W : Type) [NormedAddCommGroup W] [InnerProductSpace ℂ W] :
    (W →L[ℂ] W) →L[ℝ] W →L[ℝ] W := ContinuousLinearMap.restrictScalarsL ℂ W W ℝ ℝ

section General

variable {S : ℝ} {G : Geometry S} (P : Patch) (h : G.Exterior) (hc : G.Coordinates) {W : Type}
    [NormedAddCommGroup W] [InnerProductSpace ℂ W] [r : NormedSpace ℝ W] [IsScalarTower ℝ ℂ W]
    [FiniteDimensional ℂ W] [CompleteSpace W] (E : Massive.Block W)

/-- Uniform estimates on the optical planes give a weighted solution in the optical chart. -/
theorem chart_solution {f : ℝ × (ℝ × X) × X → W} (hf : Decay (G.box P.toWindow) (5/2) f)
    {V C : ℝ} (hC : 0 ≤ C) (hE : ∀ t (ht : t ∈ Icc 0 S) v ϑ (hϑ : ϑ ∈ P.W), |v| < V →
      ϑ ∈ interior P.K → BlockCore E (h.plane P hc ht v hϑ) C) :
    ∃ u : (ℝ × X) × X → C(Icc 0 S,W), Weighted (region (G.box P.toWindow) V) u ∧
      ∀ (t : Icc 0 S) v ϑ (hϑ : ϑ ∈ P.W), |v| < V → ϑ ∈ interior P.K → ∀ y,
        E.expr (h.plane P hc t.2 v hϑ) (fun y => u ((v,ϑ),y) t) y +
          Complex.I • u ((v,ϑ),y) t = f (t,(v,y),ϑ) := by
  obtain rfl := real_structure r
  have hA (i : Fin 2) : Decay (G.box P.toWindow) 0 (G.labels P (G.coeffA E P i)) :=
    hc.pull P h ((h.coeffA_sub E P hc i).of_sub (by norm_num) (Symbol.constant _))
  have hB : Decay (G.box P.toWindow) 0 (G.labels P (G.coeffB E P)) :=
    hc.pull P h ((h.coeffB_sub E P hc).of_sub (by norm_num) (Symbol.constant _))
  obtain ⟨u,hu,he⟩ := weighted_solution (β := coefficientL W) hA hB hf (V := V) hC
    fun t ht q hq => by
      have hϑ : q.2 ∈ P.W := P.subset (interior_subset hq.2)
      have h₁ := hE t ht q.1 q.2 hϑ hq.1 hq.2
      have h₂ (φ : X → W) (y : X) :
          E.expr (h.plane P hc ht q.1 hϑ) φ y + Complex.I • φ y =
            action (coefficientL W) (fun i y => G.labels P (G.coeffA E P i) (t,(q.1,y),q.2))
              (fun y => G.labels P (G.coeffB E P) (t,(q.1,y),q.2)) φ y :=
        h.expr_eq P hc ht q.1 hϑ E φ y
      refine ⟨fun φ hφ hφc => ?_,fun g hg δ hδ => ?_⟩
      · rw [← funext (h₂ φ)]
        exact h₁.bound φ hφ hφc
      · obtain ⟨φ,hφ,hφc,hd⟩ := h₁.dense g hg δ hδ
        refine ⟨φ,hφ,hφc,?_⟩
        rw [← funext (h₂ φ)]
        exact hd
  exact ⟨u,hu,fun t v ϑ hϑ hv hk y =>
    (h.expr_eq P hc t.2 v hϑ E (fun y => u ((v,ϑ),y) t) y).trans (he (v,ϑ) ⟨hv,hk⟩ t y)⟩

end General

namespace Prepared

variable {K : ℝ} {T : Thresholds K} {prof : Heat.Profiles} {S h η : ℝ}
    (D : Prepared K T prof S h η) (P : Patch)

/-- The connection of the optical planes is bounded on compact ranges of labels. -/
theorem spin_bounded (V : ℝ) : ∃ s : ℝ, 0 ≤ s ∧ ∀ t (ht : t ∈ Icc 0 S) v ϑ (hϑ : ϑ ∈ P.W),
    |v| < V → ϑ ∈ interior P.K → ∀ y a,
      |spin (D.exterior.plane P D.coordinates ht v hϑ).coordinates y a| ≤ s := by
  choose C h₀ hC using fun a : Fin 2 =>
    (D.coordinates.pull P D.exterior (D.exterior.spinA P D.coordinates a)).bound 0 V
  refine ⟨∑ a, C a,Finset.sum_nonneg fun a _ => h₀ a,fun t ht v ϑ hϑ hv hk y a => ?_⟩
  have h₁ : spin (D.exterior.plane P D.coordinates ht v hϑ).coordinates y a =
      D.spinA P a (D.pointA P t v ϑ y) := by
    change (D.exterior.plane P D.coordinates ht v hϑ).omega y
      ((D.exterior.plane P D.coordinates ht v hϑ).e y a) 1 0 = _
    rw [D.exterior.plane_omega,D.exterior.plane_e]
    rfl
  have h₂ := hC a t ht (v,y) hv.le ϑ (interior_subset hk)
  rw [norm_iteratedFDeriv_zero,Real.norm_eq_abs] at h₂
  rw [h₁]
  refine (h₂.trans (mul_le_of_le_one_right (h₀ a) ?_)).trans
    (Finset.single_le_sum (f := C) (fun b _ => h₀ b) (Finset.mem_univ a))
  exact Real.rpow_le_one_of_one_le_of_nonpos (one_le_weight _) (by norm_num)

/-- The estimate of the shifted second block holds with one constant on the optical planes. -/
theorem blockCore (V : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ t (ht : t ∈ Icc 0 S) v ϑ (hϑ : ϑ ∈ P.W),
    |v| < V → ϑ ∈ interior P.K →
      BlockCore block₂ (D.exterior.plane P D.coordinates ht v hϑ) C := by
  obtain ⟨c,h₁,hr⟩ := D.exterior.gamma_range P D.coordinates
  obtain ⟨s,h₂,hs⟩ := D.spin_bounded P V
  have h₀ : 0 ≤ graphCost T.C := zero_le_one.trans T.one_graph
  refine ⟨planarCost c s (graphCost T.C),planarCost_nonneg (zero_le_one.trans h₁) h₂ h₀,
    fun t ht v ϑ hϑ hv hk => ?_⟩
  have h₃ : AreaCore (D.exterior.plane P D.coordinates ht v hϑ) (graphCost T.C) :=
    (D.areaCore v (P.ang ϑ) ⟨t,ht⟩).transport (D.passage v ⟨t,ht⟩ P hϑ)
  exact h₃.core h₀ ⟨h₁,fun y w => hr _ (Geometry.point_mem P ht v hϑ y) w⟩ h₂ (hs t ht v ϑ hϑ hv hk)

/-- The weighted solution for the source `F_τ` in the optical chart of a patch. -/
theorem chartSolution (V : ℝ) : ∃ u : (ℝ × X) × X → C(Icc 0 S,W₂),
    Weighted (region (D.box P.toWindow) V) u ∧
      ∀ (t : Icc 0 S) v ϑ (hϑ : ϑ ∈ P.W), |v| < V → ϑ ∈ interior P.K → ∀ y,
        shifted (D.exterior.plane P D.coordinates t.2 v hϑ) (fun y => u ((v,ϑ),y) t) y =
          D.labels P (D.sourceA P) (t,(v,y),ϑ) := by
  obtain ⟨C,hC,hE⟩ := D.blockCore P V
  exact chart_solution P D.exterior D.coordinates block₂
    (D.coordinates.pull P D.exterior (D.exterior.sourceA P D.coordinates)) hC hE

end Prepared

end Curvature.Optical.MassiveShear
