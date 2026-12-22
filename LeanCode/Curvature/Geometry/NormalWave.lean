import Curvature.Geometry.FoliatedMetric
import Curvature.Geometry.NormalWave.Coordinates
import Curvature.Geometry.NormalWave.Density
import Curvature.Geometry.NormalWave.Split

/-!
# Scalar waves on a normal foliation

Lemma `st:geometry:wave-lemma`. The two expressions use the same local
representative of the scalar. Its open domain can be smaller than the
product chart, and need not be a product.
-/

open Filter Set Module Manifold IsManifold Bundle TopologicalSpace
open scoped ContDiff Topology Manifold Matrix
noncomputable section

namespace Curvature.NormalFoliation
open Chart Atlas

variable {E M ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Fintype ι] [DecidableEq ι]

omit [FiniteDimensional ℝ E] in
theorem Block.restrictOpen {U V : Set (ℝ × E)} {n : ℝ × E → ℝ} {h : ℝ × E → Form E}
    {g : ℝ × E → Form (ℝ × E)} (B : Block U n h g) (ho : IsOpen V) (hs : V ⊆ U) :
    Block V n h g :=
  ⟨B.ambient.mono ho hs,B.lapse.mono hs,fun z hz => B.positive z (hs hz),
    B.spatial.mono hs,fun z hz => B.spacelike z (hs hz),fun z hz => B.block z (hs hz)⟩

theorem Block.grad_pair {U : Set (ℝ × E)} {n : ℝ × E → ℝ} {h : ℝ × E → Form E}
    {g : ℝ × E → Form (ℝ × E)} (B : Block U n h g) {z : ℝ × E} (hz : z ∈ U)
    (b : Basis ι ℝ E) (u v : ℝ × E → ℝ) :
    h z (grad h u z) (grad h v z) =
      ∑ i, ∑ j, (gram (h z) b)⁻¹ i j * fderiv ℝ u z (space (b i)) *
        fderiv ℝ v z (space (b j)) := by
  rw [B.grad_lower hz]
  change spatialD u z (grad h v z) = _
  rw [← b.sum_repr (grad h v z),map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul,smul_eq_mul,B.grad_coordinate hz,Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => by
    rw [spatialD,ContinuousLinearMap.comp_apply,spaceL_apply]
    ring

namespace Data
open Block (J productBasis)

local notation "S" => 𝓘(ℝ,E)
local notation "A" => 𝓘(ℝ,ℝ × E)

variable [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {I : Opens ℝ} (d : Data (E := E) I M) {χ : OpenPartialHomeomorph M E}
    {q : I × M} {f : I × M → ℝ} {U : Set (I × M)}

set_option maxHeartbeats 550000 in
theorem wave (t : I) (hχ : χ ∈ maximalAtlas S ∞ M) (hq : q ∈ (box t χ).source)
    (ho : IsOpen U) (hu : q ∈ U) (hf : ContMDiffOn A 𝓘(ℝ,ℝ) ∞ f U)
    (b : Basis ι ℝ E) :
    let z := box t χ q
    let F := f ∘ (box t χ).symm
    let g := coefficients (box t χ) d.metric
    let n := d.lapseIn χ
    let h := d.spatialIn χ
    basisDensity (productBasis b) (g z) = n z * J h b z ∧
    d.smooth.wave f q =
      -(n z * J h b z)⁻¹ * fderiv ℝ (fun y => J h b y / n y * fderiv ℝ F y (time E)) z
        (time E) +
      (n z * J h b z)⁻¹ * ∑ i, fderiv ℝ (fun y => n y * J h b y *
        ∑ j, (gram (h y) b)⁻¹ i j * fderiv ℝ F y (space (b j))) z (space (b i)) ∧
    d.smooth.wave f q =
      -normalDerivative n (normalDerivative n F) z +
        mean h (k n g) z * normalDerivative n F z + laplacian h F z +
          h z (grad h (Real.log ∘ n) z) (grad h F z) := by
  intro z F g n h
  let ψ := box t χ
  let V := ψ.target ∩ ψ.symm ⁻¹' U
  have hψ := box_atlas t hχ
  have hv : IsOpen V := ψ.isOpen_inter_preimage_symm ho
  have hz : z ∈ V := ⟨ψ.map_source hq,by change ψ.symm (ψ q) ∈ U; rwa [ψ.left_inv hq]⟩
  have hb : Block V n h g := (d.block t hχ).restrictOpen hv
    (inter_subset_left.trans (box_target t χ).subset)
  have hc : ContDiffOn ℝ ∞ F V :=
    contMDiffOn_iff_contDiffOn.mp (hf.comp
      ((contMDiffOn_symm_of_mem_maximalAtlas hψ).mono inter_subset_left) inter_subset_right)
  rw [d.smooth.wave_inChart hψ hq ho hu hf]
  exact ⟨hb.density hz b,hb.wave_density hc hz b,hb.wave_split hc hz⟩

end Data
end Curvature.NormalFoliation
